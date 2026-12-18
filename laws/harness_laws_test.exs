defmodule Cordial.HarnessSmokeServer do
  @moduledoc false
  use Lynx.Recorder
  use GenServer

  @impl GenServer
  def init({transport, codec}) do
    {:ok,
     %{
       transport: transport,
       codec: codec,
       codec_state: codec.new(0),
       socket: nil,
       phase: :idle,
       pending: nil
     }}
  end

  @impl GenServer
  def handle_call({:start_session, endpoint, creds}, from, %{phase: :idle} = state) do
    case state.transport.connect(endpoint, :infinity) do
      {:ok, sock} ->
        case state.transport.setopts(sock, active: :once) do
          :ok ->
            case state.codec.encode(:start_session) do
              {:ok, frame} ->
                case state.transport.send(sock, frame, :infinity) do
                  :ok ->
                    {:noreply,
                     %{state | socket: sock, phase: :starting_session, pending: {from, creds}}}

                  {:error, reason} ->
                    :ok = state.transport.close(sock)
                    {:reply, {:error, reason}, %{state | socket: nil, phase: :closed}}
                end

              {:error, err} ->
                :ok = state.transport.close(sock)
                {:reply, {:error, err}, %{state | socket: nil, phase: :closed}}
            end

          {:error, reason} ->
            :ok = state.transport.close(sock)
            {:reply, {:error, reason}, %{state | socket: nil, phase: :closed}}
        end

      {:error, reason} ->
        {:reply, {:error, reason}, %{state | phase: :closed}}
    end
  end

  def handle_call({:start_session, _endpoint, _creds}, _from, state) do
    {:reply, {:error, :closed}, state}
  end

  @impl GenServer
  def handle_info(_msg, %{socket: nil} = state) do
    {:noreply, state}
  end

  def handle_info(msg, %{socket: sock, pending: pending} = state) do
    case state.transport.handle_msg(msg, sock) do
      {:data, frame} ->
        handle_frame(state, sock, pending, state.codec.decode(state.codec_state, frame))

      :closed ->
        :ok = state.transport.close(sock)
        reply_pending(pending, {:error, :closed})
        {:noreply, %{state | socket: nil, phase: :closed, pending: nil}}

      {:error, reason} ->
        :ok = state.transport.close(sock)
        reply_pending(pending, {:error, reason})
        {:noreply, %{state | socket: nil, phase: :closed, pending: nil}}

      :ignore ->
        {:noreply, state}
    end
  end

  defp handle_frame(state, sock, {from, creds}, {:ok, [:start_session_ssl], _codec_state}) do
    case state.transport.upgrade_tls(sock, creds, :infinity) do
      {:ok, tls_sock} ->
        case state.transport.setopts(tls_sock, active: :once) do
          :ok ->
            GenServer.reply(from, :ok)
            {:noreply, %{state | socket: tls_sock, phase: :session_active, pending: nil}}

          {:error, reason} ->
            :ok = state.transport.close(tls_sock)
            GenServer.reply(from, {:error, reason})
            {:noreply, %{state | socket: nil, phase: :closed, pending: nil}}
        end

      {:error, reason} ->
        :ok = state.transport.close(sock)
        GenServer.reply(from, {:error, reason})
        {:noreply, %{state | socket: nil, phase: :closed, pending: nil}}
    end
  end

  defp handle_frame(state, sock, {from, _creds}, other) do
    :ok = state.transport.close(sock)
    GenServer.reply(from, other)
    {:noreply, %{state | socket: nil, phase: :closed, pending: nil}}
  end

  defp handle_frame(state, _sock, nil, _decoded) do
    {:noreply, state}
  end

  defp reply_pending(nil, _reply), do: :ok
  defp reply_pending({from, _creds}, reply), do: GenServer.reply(from, reply)
end

defmodule Cordial.HarnessSmokeCaller do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  @impl Lynx.Client
  def init(%{transport: transport, conn: conn}, _arg) do
    %{
      transport: transport,
      conn: conn,
      result: nil
    }
  end

  @impl Lynx.Client
  def turn(%{transport: transport, conn: conn} = state) do
    result = GenServer.call(conn, {:start_session, transport, :opaque_creds}, :infinity)
    {:stop, :normal, %{state | result: result}}
  end
end

defmodule Cordial.HarnessLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{HarnessSmokeCaller, HarnessSmokeServer}
  alias Cordial.Test.{FakeDevicePeer, FakeTransport, TupleCodec}

  @peer_opts [
    responder:
      {:map, %{{:tuple_frame, :start_session} => {:reply, {:tuple_frame, :start_session_ssl}}}},
    allow_reply?: true,
    allow_delay?: true,
    allow_tls_fail?: true,
    allow_drop?: true
  ]

  laws "Transport and peer harness smoke laws" do
    dynamic &FakeTransport.connect/2
    dynamic &FakeTransport.send/3
    dynamic &FakeTransport.recv/3
    dynamic &FakeTransport.setopts/2
    dynamic &FakeTransport.controlling_process/2
    dynamic &FakeTransport.upgrade_tls/3
    dynamic &FakeTransport.close/1
    dynamic &FakeTransport.handle_msg/2

    dynamic &TupleCodec.new/1
    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/2

    server_law harness_settles_without_orphaned_callers,
      servers: [
        transport: {FakeTransport, []},
        conn: {HarnessSmokeServer, {FakeTransport, TupleCodec}}
      ],
      clients: [
        caller: {HarnessSmokeCaller, nil},
        peer: {FakeDevicePeer, @peer_opts}
      ],
      bound: [turns: 2, instances: 1],
      invariants: [
        conn: state.phase != :closed or state.pending == nil
      ],
      ensures: match?([%{state: %{pending: nil}}], servers.conn),
      trust: :native,
      proof: ~LEAN"""
      first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
      """

    server_law harness_reaches_tls_session_active,
      servers: [
        transport: {FakeTransport, []},
        conn: {HarnessSmokeServer, {FakeTransport, TupleCodec}}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder:
               {:map,
                %{{:tuple_frame, :start_session} => {:reply, {:tuple_frame, :start_session_ssl}}}},
             wait_for_send?: true,
             allow_reply?: true,
             allow_delay?: false,
             allow_tls_fail?: false,
             allow_drop?: false
           ]},
        caller: {HarnessSmokeCaller, nil}
      ],
      bound: [turns: 1, instances: 1],
      reaches: match?([%{state: %{result: :ok}}], clients.caller),
      proof: ~LEAN"""
      first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
      """

    server_law harness_reaches_tls_failure,
      servers: [
        transport: {FakeTransport, []},
        conn: {HarnessSmokeServer, {FakeTransport, TupleCodec}}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder:
               {:map,
                %{{:tuple_frame, :start_session} => {:reply, {:tuple_frame, :start_session_ssl}}}},
             wait_for_send?: true,
             allow_reply?: true,
             allow_delay?: false,
             allow_tls_fail?: true,
             allow_drop?: false
           ]},
        caller: {HarnessSmokeCaller, nil}
      ],
      bound: [turns: 2, instances: 1],
      reaches: match?([%{state: %{result: {:error, :tls_handshake_failed}}}], clients.caller),
      proof: ~LEAN"""
      first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
      """

    server_law harness_reaches_peer_drop,
      servers: [
        transport: {FakeTransport, []},
        conn: {HarnessSmokeServer, {FakeTransport, TupleCodec}}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             allow_reply?: false,
             allow_delay?: false,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        caller: {HarnessSmokeCaller, nil}
      ],
      bound: [turns: 1, instances: 1],
      reaches:
        match?([%{state: %{closed?: true}}], clients.peer) and
          match?([%{state: %{result: {:error, :closed}}}], clients.caller),
      proof: ~LEAN"""
      first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
      """
  end
end
