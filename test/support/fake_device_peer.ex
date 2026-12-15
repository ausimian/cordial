defmodule Cordial.Test.FakeDevicePeer.ClientSupport do
  @moduledoc false

  defmacro __using__(_opts) do
    if Code.ensure_loaded?(Lynx.Client) do
      quote do
        use Lynx.Client
        import Cordial.Test.FakeDevicePeer.ClientSupport, only: [impl_client: 0]
      end
    else
      quote do
        import Cordial.Test.FakeDevicePeer.ClientSupport, only: [choices: 1, impl_client: 0]
      end
    end
  end

  defmacro impl_client do
    if Code.ensure_loaded?(Lynx.Client) do
      quote do
        @impl Lynx.Client
      end
    end
  end

  defmacro choices(do: block) do
    clauses =
      for clause <- List.wrap(block) do
        case clause do
          {:->, _, [[{:when, _, [name, condition]}], body]} when is_atom(name) ->
            {name, condition, body}

          {:->, _, [[name], body]} when is_atom(name) ->
            {name, true, body}
        end
      end

    {entries, branches} =
      clauses
      |> Enum.with_index(fn {name, condition, body}, index ->
        entry = {:{}, [], [name, index, condition]}
        branch = hd(quote generated: true, do: (unquote(index) -> unquote(body)))
        {entry, branch}
      end)
      |> Enum.unzip()

    quote generated: true do
      case Cordial.Test.FakeDevicePeer.ClientSupport.__choices__(unquote(entries)) do
        unquote(branches)
      end
    end
  end

  def __choices__(clauses) when is_list(clauses) do
    available =
      for {name, index, condition} <- clauses, condition not in [false, nil], do: {name, index}

    elem(Enum.random(available), 1)
  end
end

defmodule Cordial.Test.FakeDevicePeer do
  @moduledoc """
  Nondeterministic remote device peer implemented as a `Lynx.Client` over
  `Cordial.Test.FakeTransport`.

  On each turn, `FakeDevicePeer` uses `Lynx.Client.choices/1` to:

    * `:reply` — take the next outbound frame sent by the server (or the next
      configured unsolicited frame) and push a response frame back to the
      originating socket.
    * `:delay` — take no action on this turn, exploring arbitrary scheduling
      interleavings while a response is still in flight.
    * `:fail_tls` — configure the transport endpoint so a subsequent
      `upgrade_tls/2` fails with `:tls_error`.
    * `:drop` — drop the connection (`:closed`) and exit cleanly.

  Its state stays finite (booleans plus a shrinking unsolicited list) so it is
  usable in both bounded and `turns: :infinity` Lynx `server_law`s, and its
  `init/2` / `turn/1` callbacks can also be driven directly in ExUnit tests.
  """

  use Cordial.Test.FakeDevicePeer.ClientSupport

  alias Cordial.Test.FakeTransport

  impl_client()

  def init(servers, arg) when is_map(servers) do
    opts = if is_list(arg), do: arg, else: []
    transport_key = get_opt(opts, :transport_key, :transport)
    {:ok, transport} = Map.fetch(servers, transport_key)
    status = FakeTransport.attach_peer(transport)

    %{
      transport: transport,
      active?: status == :ok,
      closed?: status == :closed,
      replied?: false,
      tls_failed?: false,
      responder: get_opt(opts, :responder, :echo),
      unsolicited: get_opt(opts, :unsolicited, []),
      allow_reply?: get_opt(opts, :allow_reply?, true),
      allow_delay?: get_opt(opts, :allow_delay?, true),
      allow_tls_fail?: get_opt(opts, :allow_tls_fail?, true),
      allow_drop?: get_opt(opts, :allow_drop?, true),
      wait_for_send?: get_opt(opts, :wait_for_send?, false),
      tls_error: get_opt(opts, :tls_error, :tls_handshake_failed)
    }
  end

  impl_client()

  def turn(%{active?: false} = state) do
    {:stop, :normal, state}
  end

  def turn(%{closed?: true} = state) do
    {:stop, :normal, state}
  end

  def turn(state) do
    if has_enabled_choice?(state) do
      choices do
        :fail_tls when state.allow_tls_fail? and not state.tls_failed? ->
          case FakeTransport.set_tls_result(state.transport, {:error, state.tls_error}) do
            :ok ->
              {:ok, %{state | tls_failed?: true}}

            {:error, :closed} ->
              {:stop, :normal, %{state | closed?: true}}
          end

        :reply when state.allow_reply? ->
          do_reply(state)

        :delay when state.allow_delay? ->
          {:ok, state}

        :drop when state.allow_drop? ->
          :ok = FakeTransport.peer_close(state.transport)
          {:stop, :closed, %{state | closed?: true}}
      end
    else
      {:ok, state}
    end
  end

  defp has_enabled_choice?(state) do
    (state.allow_tls_fail? and not state.tls_failed?) or
      state.allow_reply? or
      state.allow_delay? or
      state.allow_drop?
  end

  defp do_reply(%{wait_for_send?: true} = state) do
    case FakeTransport.peer_recv_socket(state.transport, :infinity) do
      {:ok, sock, frame} ->
        send_response(state, sock, respond(state.responder, frame))

      {:error, _reason} ->
        {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp do_reply(state) do
    case FakeTransport.peer_take_sent_socket(state.transport) do
      {:ok, sock, frame} ->
        send_response(state, sock, respond(state.responder, frame))

      :empty ->
        push_unsolicited(state)

      {:error, :closed} ->
        {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp push_unsolicited(%{unsolicited: []} = state), do: {:ok, state}

  defp push_unsolicited(%{unsolicited: [frame | rest]} = state) do
    case FakeTransport.peer_send(state.transport, frame) do
      :ok ->
        {:ok, %{state | unsolicited: rest, replied?: true}}

      {:error, :no_connection} ->
        {:ok, state}

      {:error, _reason} ->
        {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp send_response(state, _sock, :noreply), do: {:ok, state}

  defp send_response(state, _sock, :close) do
    :ok = FakeTransport.peer_close(state.transport)
    {:stop, :closed, %{state | closed?: true}}
  end

  defp send_response(state, sock, {:error, reason}) do
    case FakeTransport.peer_error(sock, reason) do
      :ok -> {:stop, :normal, %{state | closed?: true}}
      {:error, _} -> {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp send_response(state, sock, {:reply, reply_frame}) do
    case FakeTransport.peer_send(sock, reply_frame) do
      :ok ->
        {:ok, %{state | replied?: true}}

      {:error, _reason} ->
        {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp send_response(state, sock, {:reply_many, frames}) when is_list(frames) do
    push_frames(state, sock, frames)
  end

  defp push_frames(state, _sock, []), do: {:ok, state}

  defp push_frames(state, sock, [frame | rest]) do
    case FakeTransport.peer_send(sock, frame) do
      :ok -> push_frames(%{state | replied?: true}, sock, rest)
      {:error, _reason} -> {:stop, :normal, %{state | closed?: true}}
    end
  end

  defp respond(:echo, frame), do: {:reply, frame}

  defp respond({:static, reply_frame}, _frame), do: {:reply, reply_frame}

  defp respond({:map, replies}, frame) when is_map(replies) do
    case Map.fetch(replies, frame) do
      {:ok, action} -> action
      :error -> :noreply
    end
  end

  defp respond({mod, fun}, frame) when is_atom(mod) and is_atom(fun) do
    apply(mod, fun, [frame])
  end

  defp respond(fun, frame) when is_function(fun, 1) do
    fun.(frame)
  end

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end
