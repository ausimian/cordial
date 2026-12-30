defmodule Cordial.Machine.Lockdown do
  @moduledoc """
  Pure Sans-I/O state machine modeling the `lockdownd` protocol lifecycle,
  including request serialization, authentication gating, mid-stream TLS
  upgrade after `StartSession`, `StartService`, `StopSession`, and clean
  caller failure on disconnect.
  """

  alias Cordial.Error

  @type phase ::
          :connected
          | :starting_session
          | :upgrading_tls
          | :session_active
          | :stopping
          | :closed

  @type request ::
          :query_type
          | {:get_value, domain :: String.t() | nil, key :: String.t() | nil}
          | {:pair, pair_record :: term()}
          | {:validate_pair, pair_record :: term()}
          | {:unpair, pair_record :: term()}
          | {:start_session, host_id :: String.t(), system_buid :: String.t(),
             pair_record :: term()}
          | {:start_service, service_name :: String.t()}
          | :stop_session

  @type action ::
          {:send, map()}
          | {:upgrade_tls, term()}
          | {:reply, term(), term()}
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          session_id: String.t() | nil,
          ssl_enabled?: boolean(),
          pending: {term(), term()} | nil,
          queue: [{term(), request()}]
        }

  defstruct phase: :connected,
            session_id: nil,
            ssl_enabled?: false,
            pending: nil,
            queue: []

  @doc """
  Creates a new `Lockdown` state machine in the `:connected` phase.
  """
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc """
  Advances the `Lockdown` state machine by one event, returning
  `{next_state, actions}`.
  """
  @spec step(t(), term()) :: {t(), [action()]}

  # Calls when already closed fail immediately.
  def step(%__MODULE__{phase: :closed} = state, {:call, from, _request}) do
    {state, [{:reply, from, {:error, Error.new(:closed)}}]}
  end

  # When another request or TLS upgrade is in flight, queue the caller.
  def step(%__MODULE__{pending: pending, queue: queue} = state, {:call, from, request})
      when pending != nil do
    {%{state | queue: append(queue, {from, request})}, []}
  end

  # Idle call dispatch (pending == nil).
  def step(%__MODULE__{pending: nil, queue: queue} = state, {:call, from, request}) do
    case dispatch_one(state, from, request) do
      {:in_flight, next_state, action} ->
        {next_state, [action]}

      {:immediate, next_state, action} ->
        drain_queue(queue, next_state, [action])
    end
  end

  # TLS upgrade completed successfully.
  def step(
        %__MODULE__{phase: :upgrading_tls, pending: {from, :upgrading_tls}, queue: queue} = state,
        :tls_upgraded
      ) do
    next_state = %{state | phase: :session_active, ssl_enabled?: true, pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, :ok}])
  end

  # TLS upgrade failed: fail pending + all queued callers and close.
  def step(%__MODULE__{phase: :upgrading_tls} = state, {:tls_failed, reason}) do
    fail_all_and_close(state, Error.new(:tls_failed, reason))
  end

  # Incoming response frame while a request is pending (never during :upgrading_tls).
  def step(%__MODULE__{phase: :upgrading_tls} = state, {:frame, _msg}) do
    fail_all_and_close(state, Error.new(:invalid_frame, :frame_during_tls_upgrade))
  end

  def step(%__MODULE__{pending: {from, request}} = state, {:frame, msg}) when is_map(msg) do
    handle_response(state, from, request, msg)
  end

  def step(%__MODULE__{pending: nil} = state, {:frame, _msg}) do
    {state, []}
  end

  # Request timeout: if the in-flight request timed out, close the stream so a
  # late peer response cannot be mistaken for the next request's reply. If the
  # timed-out caller is still queued, drop it without closing the stream.
  def step(%__MODULE__{phase: :closed} = state, {:timeout, _from}), do: {state, []}

  def step(%__MODULE__{pending: {from, _req}, queue: queue} = state, {:timeout, from}) do
    close_with_reply(state, {:reply, from, {:error, Error.new(:timeout)}}, queue)
  end

  def step(%__MODULE__{queue: queue} = state, {:timeout, from}) do
    case remove_queued(queue, from) do
      {:found, rest} ->
        {%{state | queue: rest}, [{:reply, from, {:error, Error.new(:timeout)}}]}

      :not_found ->
        {state, []}
    end
  end

  # Transport closed or errored: fail pending + all queued callers and close.
  def step(%__MODULE__{phase: :closed} = state, :closed), do: {state, []}

  def step(%__MODULE__{} = state, :closed) do
    fail_all_and_close(state, Error.new(:closed))
  end

  def step(%__MODULE__{phase: :closed} = state, {:error, _reason}), do: {state, []}

  def step(%__MODULE__{} = state, {:error, %Error{} = err}) do
    fail_all_and_close(state, err)
  end

  def step(%__MODULE__{} = state, {:error, reason}) do
    fail_all_and_close(state, Error.new(:transport_error, reason))
  end

  def step(%__MODULE__{} = state, _other) do
    {state, []}
  end

  # ---------------------------------------------------------------------------
  # Non-recursive single-request dispatch (always called with pending == nil)
  # ---------------------------------------------------------------------------

  defp dispatch_one(%__MODULE__{phase: phase} = state, from, :query_type)
       when phase in [:connected, :session_active] do
    wire = base_request("QueryType")
    {:in_flight, %{state | pending: {from, :query_type}}, {:send, wire}}
  end

  defp dispatch_one(%__MODULE__{phase: phase} = state, from, {:get_value, domain, key})
       when phase in [:connected, :session_active] do
    wire =
      base_request("GetValue")
      |> maybe_put("Domain", domain)
      |> maybe_put("Key", key)

    {:in_flight, %{state | pending: {from, {:get_value, domain, key}}}, {:send, wire}}
  end

  defp dispatch_one(%__MODULE__{phase: :connected} = state, from, {:pair, pair_record}) do
    wire = Map.put(base_request("Pair"), "PairRecord", pair_record)
    {:in_flight, %{state | pending: {from, {:pair, pair_record}}}, {:send, wire}}
  end

  defp dispatch_one(%__MODULE__{phase: :connected} = state, from, {:validate_pair, pair_record}) do
    wire = Map.put(base_request("ValidatePair"), "PairRecord", pair_record)
    {:in_flight, %{state | pending: {from, {:validate_pair, pair_record}}}, {:send, wire}}
  end

  defp dispatch_one(%__MODULE__{phase: :connected} = state, from, {:unpair, pair_record}) do
    wire = Map.put(base_request("Unpair"), "PairRecord", pair_record)
    {:in_flight, %{state | pending: {from, {:unpair, pair_record}}}, {:send, wire}}
  end

  defp dispatch_one(
         %__MODULE__{phase: :connected} = state,
         from,
         {:start_session, host_id, system_buid, pair_record}
       ) do
    wire =
      base_request("StartSession")
      |> Map.put("HostID", host_id)
      |> Map.put("SystemBUID", system_buid)

    next_state = %{
      state
      | phase: :starting_session,
        pending: {from, {:start_session, pair_record}}
    }

    {:in_flight, next_state, {:send, wire}}
  end

  # Privileged call in unauthenticated phase: reject without emitting any wire frame.
  defp dispatch_one(%__MODULE__{phase: :connected} = state, from, {:start_service, _service_name}) do
    {:immediate, state, {:reply, from, {:error, Error.new(:not_authenticated)}}}
  end

  defp dispatch_one(
         %__MODULE__{phase: :session_active} = state,
         from,
         {:start_service, service_name}
       ) do
    wire = Map.put(base_request("StartService"), "Service", service_name)
    {:in_flight, %{state | pending: {from, {:start_service, service_name}}}, {:send, wire}}
  end

  defp dispatch_one(
         %__MODULE__{phase: :session_active, session_id: sid} = state,
         from,
         :stop_session
       )
       when sid != nil do
    wire = Map.put(base_request("StopSession"), "SessionID", sid)
    next_state = %{state | phase: :stopping, pending: {from, :stop_session}}
    {:in_flight, next_state, {:send, wire}}
  end

  defp dispatch_one(%__MODULE__{phase: phase} = state, from, _request) do
    {:immediate, state, {:reply, from, {:error, Error.new(:invalid_state, phase)}}}
  end

  # ---------------------------------------------------------------------------
  # Structurally recursive queue draining (decreases directly on `queue`)
  # ---------------------------------------------------------------------------

  @doc false
  # The server has not started writing this frame. Undo the speculative
  # phase change, then let the next caller dispatch on the same stream.
  @spec expire_unsent(t()) :: {t(), [action()]}
  def expire_unsent(%__MODULE__{pending: {from, _}, queue: queue} = state) do
    phase =
      case state.phase do
        :starting_session -> :connected
        :stopping -> :session_active
        other -> other
      end

    idle = %{state | phase: phase, pending: nil, queue: []}
    drain_queue(queue, idle, [{:reply, from, {:error, Error.new(:timeout)}}])
  end

  defp drain_queue([], state, rev_actions) do
    {%{state | queue: []}, :lists.reverse(rev_actions)}
  end

  defp drain_queue([{from, req} | rest], state, rev_actions) do
    case dispatch_one(state, from, req) do
      {:in_flight, next_state, action} ->
        {%{next_state | queue: rest}, :lists.reverse([action | rev_actions])}

      {:immediate, next_state, action} ->
        drain_queue(rest, next_state, [action | rev_actions])
    end
  end

  # ---------------------------------------------------------------------------
  # Response handling
  # ---------------------------------------------------------------------------

  defp handle_response(
         %__MODULE__{queue: queue} = state,
         from,
         {:start_session, _pair_record},
         %{"Error" => err}
       ) do
    next_state = %{
      state
      | phase: :connected,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    drain_queue(queue, next_state, [{:reply, from, {:error, Error.new(:lockdown_error, err)}}])
  end

  defp handle_response(
         %__MODULE__{phase: :starting_session, queue: queue} = state,
         from,
         {:start_session, pair_record},
         %{"SessionID" => sid} = msg
       )
       when is_binary(sid) do
    if Map.get(msg, "EnableSessionSSL") == true do
      next_state = %{
        state
        | phase: :upgrading_tls,
          session_id: sid,
          ssl_enabled?: false,
          pending: {from, :upgrading_tls}
      }

      {next_state, [{:upgrade_tls, pair_record}]}
    else
      next_state = %{
        state
        | phase: :session_active,
          session_id: sid,
          ssl_enabled?: false,
          pending: nil,
          queue: []
      }

      drain_queue(queue, next_state, [{:reply, from, :ok}])
    end
  end

  defp handle_response(
         %__MODULE__{phase: :starting_session, queue: queue} = state,
         from,
         {:start_session, _},
         _
       ) do
    next_state = %{
      state
      | phase: :connected,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    drain_queue(queue, next_state, [
      {:reply, from, {:error, Error.new(:invalid_frame, :missing_session_id)}}
    ])
  end

  defp handle_response(
         %__MODULE__{phase: :stopping, ssl_enabled?: true, queue: queue} = state,
         from,
         :stop_session,
         %{"Error" => err}
       ) do
    close_with_reply(state, {:reply, from, {:error, Error.new(:lockdown_error, err)}}, queue)
  end

  defp handle_response(
         %__MODULE__{phase: :stopping, ssl_enabled?: true, queue: queue} = state,
         from,
         :stop_session,
         _
       ) do
    close_with_reply(state, {:reply, from, :ok}, queue)
  end

  defp handle_response(
         %__MODULE__{phase: :stopping, queue: queue} = state,
         from,
         :stop_session,
         %{"Error" => err}
       ) do
    next_state = %{
      state
      | phase: :connected,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    drain_queue(queue, next_state, [{:reply, from, {:error, Error.new(:lockdown_error, err)}}])
  end

  defp handle_response(
         %__MODULE__{phase: :stopping, queue: queue} = state,
         from,
         :stop_session,
         _
       ) do
    next_state = %{
      state
      | phase: :connected,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    drain_queue(queue, next_state, [{:reply, from, :ok}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, _request, %{"Error" => err}) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, {:error, Error.new(:lockdown_error, err)}}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, :query_type, %{"Type" => type}) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, {:ok, type}}])
  end

  defp handle_response(
         %__MODULE__{queue: queue} = state,
         from,
         {:get_value, _domain, _key},
         %{"Value" => value}
       ) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, {:ok, value}}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, {:pair, _}, msg) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, {:ok, msg}}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, {:validate_pair, _}, _msg) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, :ok}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, {:unpair, _}, _msg) do
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, :ok}])
  end

  defp handle_response(
         %__MODULE__{queue: queue} = state,
         from,
         {:start_service, _},
         %{"Port" => port} = msg
       )
       when is_integer(port) and port >= 1 and port <= 65_535 do
    ssl? = Map.get(msg, "EnableServiceSSL") == true
    next_state = %{state | pending: nil, queue: []}
    drain_queue(queue, next_state, [{:reply, from, {:ok, %{port: port, ssl?: ssl?}}}])
  end

  defp handle_response(%__MODULE__{queue: queue} = state, from, _request, _msg) do
    next_state = %{state | pending: nil, queue: []}

    drain_queue(queue, next_state, [
      {:reply, from, {:error, Error.new(:invalid_frame, :unexpected_lockdown_response)}}
    ])
  end

  # ---------------------------------------------------------------------------
  # Failure cleanup & list helpers
  # ---------------------------------------------------------------------------

  defp close_with_reply(state, reply_action, queue) do
    queue_replies = fail_queue(queue, Error.new(:closed))

    next_state = %{
      state
      | phase: :closed,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    {next_state, [reply_action | append(queue_replies, :close)]}
  end

  defp remove_queued([], _from), do: :not_found
  defp remove_queued([{from, _req} | rest], from), do: {:found, rest}

  defp remove_queued([entry | rest], from) do
    case remove_queued(rest, from) do
      {:found, next_rest} -> {:found, [entry | next_rest]}
      :not_found -> :not_found
    end
  end

  defp fail_all_and_close(%__MODULE__{pending: pending, queue: queue} = state, err) do
    pending_replies =
      case pending do
        {from, _req} -> [{:reply, from, {:error, err}}]
        nil -> []
      end

    queue_replies = fail_queue(queue, err)

    next_state = %{
      state
      | phase: :closed,
        session_id: nil,
        ssl_enabled?: false,
        pending: nil,
        queue: []
    }

    {next_state, append_list(pending_replies, append(queue_replies, :close))}
  end

  defp fail_queue([], _err), do: []

  defp fail_queue([{from, _req} | rest], err),
    do: [{:reply, from, {:error, err}} | fail_queue(rest, err)]

  defp base_request(name) do
    %{
      "Label" => "cordial",
      "ProtocolVersion" => "2",
      "Request" => name
    }
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, value), do: Map.put(map, key, value)

  defp append([], item), do: [item]
  defp append([h | t], item), do: [h | append(t, item)]

  defp append_list([], ys), do: ys
  defp append_list([h | t], ys), do: [h | append_list(t, ys)]
end
