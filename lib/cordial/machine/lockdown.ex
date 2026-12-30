defmodule Cordial.Machine.Lockdown do
  @moduledoc """
  Pure Sans-I/O state machine for one `lockdownd` connection, driven one
  request at a time. It covers authentication gating, the mid-stream TLS
  upgrade after `StartSession`, `StartService`, and closing the connection
  on `StopSession` or failure.

  The machine has no callers and no queue. Its driver feeds it one request,
  runs the returned actions and feeds back what the transport produced.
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
          | {:reply, term()}
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          session_id: String.t() | nil,
          ssl_enabled?: boolean(),
          pending: term()
        }

  defstruct phase: :connected,
            session_id: nil,
            ssl_enabled?: false,
            pending: nil

  @doc """
  Creates a new `Lockdown` state machine in the `:connected` phase.
  """
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc """
  Advances the `Lockdown` state machine by one event, returning
  `{next_state, actions}`.

  Events are `{:request, request}`, `{:frame, message}`, `:tls_upgraded`,
  `{:tls_failed, reason}`, `:timeout`, `:closed` and `{:error, reason}`.
  """
  @spec step(t(), term()) :: {t(), [action()]}

  # Requests on a closed connection fail immediately.
  def step(%__MODULE__{phase: :closed} = state, {:request, _request}) do
    {state, [{:reply, {:error, Error.new(:closed)}}]}
  end

  # One request at a time. A second request emits no wire frame.
  def step(%__MODULE__{pending: pending} = state, {:request, _request}) when pending != nil do
    {state, [{:reply, {:error, Error.new(:invalid_state, :busy)}}]}
  end

  def step(%__MODULE__{pending: nil} = state, {:request, request}) do
    dispatch(state, request)
  end

  # TLS upgrade completed successfully.
  def step(%__MODULE__{phase: :upgrading_tls, pending: :upgrading_tls} = state, :tls_upgraded) do
    {%{state | phase: :session_active, ssl_enabled?: true, pending: nil}, [{:reply, :ok}]}
  end

  def step(%__MODULE__{phase: :upgrading_tls} = state, {:tls_failed, reason}) do
    fail_and_close(state, Error.new(:tls_failed, reason))
  end

  # No frame may arrive between the StartSession reply and the handshake.
  def step(%__MODULE__{phase: :upgrading_tls} = state, {:frame, _msg}) do
    fail_and_close(state, Error.new(:invalid_frame, :frame_during_tls_upgrade))
  end

  def step(%__MODULE__{pending: pending} = state, {:frame, msg})
      when pending != nil and is_map(msg) do
    handle_response(state, pending, msg)
  end

  def step(%__MODULE__{pending: pending} = state, {:frame, _msg}) when pending != nil do
    fail_and_close(state, Error.new(:invalid_frame, :expected_map_frame))
  end

  # Once a request is in flight, a timeout closes the stream so a late reply
  # cannot be mistaken for the answer to the next request.
  def step(%__MODULE__{phase: :closed} = state, :timeout), do: {state, []}

  def step(%__MODULE__{pending: pending} = state, :timeout) when pending != nil do
    fail_and_close(state, Error.new(:timeout))
  end

  # Transport closed or errored: fail the request in flight and close.
  def step(%__MODULE__{phase: :closed} = state, :closed), do: {state, []}

  def step(%__MODULE__{} = state, :closed) do
    fail_and_close(state, Error.new(:closed))
  end

  def step(%__MODULE__{phase: :closed} = state, {:error, _reason}), do: {state, []}

  def step(%__MODULE__{} = state, {:error, %Error{} = err}) do
    fail_and_close(state, err)
  end

  def step(%__MODULE__{} = state, {:error, reason}) do
    fail_and_close(state, Error.new(:transport_error, reason))
  end

  def step(%__MODULE__{} = state, _other) do
    {state, []}
  end

  # ---------------------------------------------------------------------------
  # Request dispatch (always called with pending == nil)
  # ---------------------------------------------------------------------------

  defp dispatch(%__MODULE__{phase: phase} = state, :query_type)
       when phase in [:connected, :session_active] do
    {%{state | pending: :query_type}, [{:send, base_request("QueryType")}]}
  end

  defp dispatch(%__MODULE__{phase: phase} = state, {:get_value, domain, key})
       when phase in [:connected, :session_active] do
    wire =
      base_request("GetValue")
      |> maybe_put("Domain", domain)
      |> maybe_put("Key", key)

    {%{state | pending: {:get_value, domain, key}}, [{:send, wire}]}
  end

  defp dispatch(%__MODULE__{phase: phase} = state, {:pair, pair_record})
       when phase in [:connected, :session_active] do
    wire = Map.put(base_request("Pair"), "PairRecord", pair_record)
    {%{state | pending: {:pair, pair_record}}, [{:send, wire}]}
  end

  defp dispatch(%__MODULE__{phase: phase} = state, {:validate_pair, pair_record})
       when phase in [:connected, :session_active] do
    wire = Map.put(base_request("ValidatePair"), "PairRecord", pair_record)
    {%{state | pending: {:validate_pair, pair_record}}, [{:send, wire}]}
  end

  defp dispatch(%__MODULE__{phase: phase} = state, {:unpair, pair_record})
       when phase in [:connected, :session_active] do
    wire = Map.put(base_request("Unpair"), "PairRecord", pair_record)
    {%{state | pending: {:unpair, pair_record}}, [{:send, wire}]}
  end

  defp dispatch(
         %__MODULE__{phase: :connected} = state,
         {:start_session, host_id, system_buid, pair_record}
       ) do
    wire =
      base_request("StartSession")
      |> Map.put("HostID", host_id)
      |> Map.put("SystemBUID", system_buid)

    next_state = %{state | phase: :starting_session, pending: {:start_session, pair_record}}
    {next_state, [{:send, wire}]}
  end

  # Privileged requests before authentication: reject without a wire frame.
  defp dispatch(%__MODULE__{phase: :connected} = state, {:start_service, _service_name}) do
    {state, [{:reply, {:error, Error.new(:not_authenticated)}}]}
  end

  defp dispatch(%__MODULE__{phase: :connected} = state, :stop_session) do
    {state, [{:reply, {:error, Error.new(:not_authenticated)}}]}
  end

  defp dispatch(%__MODULE__{phase: :session_active} = state, {:start_service, service_name}) do
    wire = Map.put(base_request("StartService"), "Service", service_name)
    {%{state | pending: {:start_service, service_name}}, [{:send, wire}]}
  end

  defp dispatch(%__MODULE__{phase: :session_active, session_id: sid} = state, :stop_session)
       when sid != nil do
    wire = Map.put(base_request("StopSession"), "SessionID", sid)
    {%{state | phase: :stopping, pending: :stop_session}, [{:send, wire}]}
  end

  defp dispatch(%__MODULE__{phase: phase} = state, _request) do
    {state, [{:reply, {:error, Error.new(:invalid_state, phase)}}]}
  end

  # ---------------------------------------------------------------------------
  # Response handling
  # ---------------------------------------------------------------------------

  # A rejected StartSession leaves the connection usable, so the caller can
  # pair and try again.
  defp handle_response(state, {:start_session, _pair_record}, %{"Error" => err}) do
    {unauthenticated(state), [{:reply, {:error, Error.new(:lockdown_error, err)}}]}
  end

  defp handle_response(
         %__MODULE__{phase: :starting_session} = state,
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
          pending: :upgrading_tls
      }

      {next_state, [{:upgrade_tls, pair_record}]}
    else
      next_state = %{
        state
        | phase: :session_active,
          session_id: sid,
          ssl_enabled?: false,
          pending: nil
      }

      {next_state, [{:reply, :ok}]}
    end
  end

  defp handle_response(%__MODULE__{phase: :starting_session} = state, {:start_session, _}, _) do
    {unauthenticated(state), [{:reply, {:error, Error.new(:invalid_frame, :missing_session_id)}}]}
  end

  # Any StopSession reply ends the connection, with or without TLS.
  defp handle_response(%__MODULE__{phase: :stopping} = state, :stop_session, %{"Error" => err}) do
    {closed(state), [{:reply, {:error, Error.new(:lockdown_error, err)}}, :close]}
  end

  defp handle_response(%__MODULE__{phase: :stopping} = state, :stop_session, _msg) do
    {closed(state), [{:reply, :ok}, :close]}
  end

  defp handle_response(state, _request, %{"Error" => err}) do
    {%{state | pending: nil}, [{:reply, {:error, Error.new(:lockdown_error, err)}}]}
  end

  defp handle_response(state, :query_type, %{"Type" => type}) do
    {%{state | pending: nil}, [{:reply, {:ok, type}}]}
  end

  defp handle_response(state, {:get_value, _domain, _key}, %{"Value" => value}) do
    {%{state | pending: nil}, [{:reply, {:ok, value}}]}
  end

  defp handle_response(state, {:pair, _}, msg) do
    {%{state | pending: nil}, [{:reply, {:ok, msg}}]}
  end

  defp handle_response(state, {:validate_pair, _}, _msg) do
    {%{state | pending: nil}, [{:reply, :ok}]}
  end

  defp handle_response(state, {:unpair, _}, _msg) do
    {%{state | pending: nil}, [{:reply, :ok}]}
  end

  defp handle_response(state, {:start_service, _}, %{"Port" => port} = msg)
       when is_integer(port) and port >= 1 and port <= 65_535 do
    ssl? = Map.get(msg, "EnableServiceSSL") == true
    {%{state | pending: nil}, [{:reply, {:ok, %{port: port, ssl?: ssl?}}}]}
  end

  defp handle_response(state, _request, _msg) do
    {%{state | pending: nil},
     [{:reply, {:error, Error.new(:invalid_frame, :unexpected_lockdown_response)}}]}
  end

  # ---------------------------------------------------------------------------
  # Failure cleanup & helpers
  # ---------------------------------------------------------------------------

  defp fail_and_close(%__MODULE__{pending: nil} = state, _err) do
    {closed(state), [:close]}
  end

  defp fail_and_close(%__MODULE__{} = state, err) do
    {closed(state), [{:reply, {:error, err}}, :close]}
  end

  defp closed(state) do
    %{state | phase: :closed, session_id: nil, ssl_enabled?: false, pending: nil}
  end

  defp unauthenticated(state) do
    %{state | phase: :connected, session_id: nil, ssl_enabled?: false, pending: nil}
  end

  defp base_request(name) do
    %{
      "Label" => "cordial",
      "ProtocolVersion" => "2",
      "Request" => name
    }
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, value), do: Map.put(map, key, value)
end
