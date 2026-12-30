defmodule Cordial.LockdownConnLawDirectTransport do
  @moduledoc false
  @behaviour Cordial.Transport

  use Lynx.Recorder

  @impl Cordial.Transport
  def connect(_endpoint, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def send(:plain_sock, _frame, _timeout), do: :ok
  def send(:tls_sock, _frame, _timeout), do: :ok
  def send(_sock, _frame, _timeout), do: {:error, :closed}

  @impl Cordial.Transport
  def recv(_sock, _len, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def setopts(:plain_sock, _opts), do: :ok
  def setopts(:tls_sock, _opts), do: :ok
  def setopts(_sock, _opts), do: {:error, :closed}

  @impl Cordial.Transport
  def controlling_process(_sock, _pid), do: :ok

  @impl Cordial.Transport
  def upgrade_tls(:plain_sock, :fail_tls, _timeout), do: {:error, :tls_handshake_failed}
  def upgrade_tls(:plain_sock, _creds, _timeout), do: {:ok, :tls_sock}
  def upgrade_tls(_sock, _creds, _timeout), do: {:error, :already_tls}

  @impl Cordial.Transport
  def close(_sock), do: :ok

  @impl Cordial.Transport
  def handle_msg({:direct_transport, :data, frame}, :plain_sock), do: {:data, frame}
  def handle_msg({:direct_transport, :data, frame}, :tls_sock), do: {:data, frame}
  def handle_msg({:direct_transport, :closed, :ok}, :plain_sock), do: :closed
  def handle_msg({:direct_transport, :closed, :ok}, :tls_sock), do: :closed
  def handle_msg({:direct_transport, :error, reason}, :plain_sock), do: {:error, reason}
  def handle_msg({:direct_transport, :error, reason}, :tls_sock), do: {:error, reason}
  def handle_msg(_msg, _sock), do: :ignore
end

defmodule Cordial.LockdownConnUnboundedClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.LockdownConn

  @impl Lynx.Client
  def init(%{conn: conn}, _arg), do: conn

  @impl Lynx.Client
  def turn(conn) do
    choices do
      :attach ->
        _res = LockdownConn.attach(conn, :plain_sock, :infinity)
        {:ok, conn}

      :query_type ->
        _res = LockdownConn.query_type(conn, :infinity)
        {:ok, conn}

      :get_value ->
        _res = LockdownConn.get_value(conn, [domain: nil, key: "DeviceName"], :infinity)
        {:ok, conn}

      :pair ->
        _res = LockdownConn.pair(conn, :opaque_creds, :infinity)
        {:ok, conn}

      :validate_pair ->
        _res = LockdownConn.validate_pair(conn, :opaque_creds, :infinity)
        {:ok, conn}

      :unpair ->
        _res = LockdownConn.unpair(conn, :opaque_creds, :infinity)
        {:ok, conn}

      :start_session_ssl ->
        _res = LockdownConn.start_session(conn, "h1", "b1", :opaque_creds, :infinity)
        {:ok, conn}

      :start_session_fail_tls ->
        _res = LockdownConn.start_session(conn, "h1", "b1", :fail_tls, :infinity)
        {:ok, conn}

      :start_service ->
        _res = LockdownConn.start_service(conn, "svc", :infinity)
        {:ok, conn}

      :stop_session ->
        _res = LockdownConn.stop_session(conn, :infinity)
        {:ok, conn}

      :peer_start_session_ssl ->
        Kernel.send(
          conn,
          {:direct_transport, :data,
           {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}}
        )

        {:ok, conn}

      :peer_start_session_plain ->
        Kernel.send(
          conn,
          {:direct_transport, :data,
           {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => false}}}
        )

        {:ok, conn}

      :peer_start_service ->
        Kernel.send(
          conn,
          {:direct_transport, :data,
           {:tuple_frame, %{"Port" => 62_078, "EnableServiceSSL" => true}}}
        )

        {:ok, conn}

      :peer_ok_map ->
        Kernel.send(
          conn,
          {:direct_transport, :data, {:tuple_frame, %{"Type" => "lockdown", "Value" => 1}}}
        )

        {:ok, conn}

      :peer_error_map ->
        Kernel.send(
          conn,
          {:direct_transport, :data, {:tuple_frame, %{"Error" => "PasswordProtected"}}}
        )

        {:ok, conn}

      :peer_closed ->
        Kernel.send(conn, {:direct_transport, :closed, :ok})
        {:ok, conn}

      :peer_transport_error ->
        Kernel.send(conn, {:direct_transport, :error, :econnreset})
        {:ok, conn}

      :crash ->
        {:stop, :crashed, conn}
    end
  end
end

defmodule Cordial.LockdownConnUnboundedLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    LockdownConnLawDirectTransport,
    LockdownConnUnboundedClient
  }

  alias Cordial.Server.LockdownConn
  alias Cordial.Test.TupleCodec

  @direct_conn_opts [
    transport: LockdownConnLawDirectTransport,
    codec: TupleCodec
  ]

  @doc false
  def conn_invariant?(state) do
    m = state.machine

    state.timers == [] and
      (m.phase != :session_active or m.session_id != nil) and
      (m.pending != nil or m.queue == []) and
      (m.phase != :upgrading_tls or match?({_from, :upgrading_tls}, m.pending))
  end

  laws "Server.LockdownConn unbounded" do
    postlude "postlude/lockdown_conn_unbounded"

    dynamic &LockdownConnLawDirectTransport.send/3
    dynamic &LockdownConnLawDirectTransport.setopts/2
    dynamic &LockdownConnLawDirectTransport.upgrade_tls/3
    dynamic &LockdownConnLawDirectTransport.close/1
    dynamic &LockdownConnLawDirectTransport.handle_msg/2

    dynamic &TupleCodec.new/1
    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/2
    dynamic &TupleCodec.buffered?/1

    # Clients use :infinity. ExUnit covers the local BEAM clock and absolute
    # timers, which Lynx does not model.
    cutoff &Cordial.Server.RequestTimer.deadline/1
    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.NullFrame
    cutoff &Cordial.Wire.Buffer.feed/2

    server_law lockdown_conn_unbounded_invariants,
      servers: [
        conn: {LockdownConn, @direct_conn_opts}
      ],
      clients: [
        actors: {LockdownConnUnboundedClient, nil}
      ],
      bound: :infinity,
      invariants: [conn: conn_invariant?(state)],
      proof: ~LEAN"""
      intro depth turns instances
      refine Lynx.Servers.invariably_of_receives_single _ _ _ _ _ _
        LockdownConnUnboundedProofs.ValidState LockdownConnUnboundedProofs.LockdownReceived
        (fun _ => LockdownConnUnboundedProofs.valid_state_implies_invariant)
        (LockdownConnUnboundedProofs.lockdown_conn_keeps depth)
        (by
          have hcb : ∀ (f : Lynx.Term → Lynx.Result) (x : Lynx.Term),
              Lynx.Servers.GenServer.callback (some f) (· x) = f x := fun _ _ => rfl
          rw [hcb]
          exact LockdownConnUnboundedProofs.lockdown_conn_init depth)
        fun role inside _ => ?_
      simp only [List.mem_singleton] at inside
      subst inside
      exact ⟨fun _ found _ => by cases found; exact .ofExcept _,
        fun _ found _ => by cases found; exact LockdownConnUnboundedProofs.client_turn_publishes _ _⟩
      """
  end
end
