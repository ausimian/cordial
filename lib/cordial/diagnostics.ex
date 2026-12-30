defmodule Cordial.Diagnostics do
  @moduledoc """
  Client for the iOS `com.apple.mobile.diagnostics_relay` service.

  Built on `Cordial.open_service/3` and `Cordial.Channel` length-prefixed plist
  helpers. Every function accepts a polymorphic `Cordial.target()`:

    * `%Cordial.Device{}` — avoids an extra `ListDevices` round-trip.
    * `udid :: String.t()` — resolved via `usbmuxd`.
    * `conn :: GenServer.server()` — an already-open authenticated
      `Cordial.Lockdown` session (reused without stopping or closing it).

  Each operation opens a `com.apple.mobile.diagnostics_relay` channel, performs
  the requested command, sends `Goodbye` cleanly before closing the channel
  when the peer is still connected, and returns a structured result or
  `{:error, %Cordial.Error{}}`.

  ## Shared Options

  Discovered devices and borrowed sessions supply their own endpoint and
  transport. Conflicting options raise `ArgumentError`. The defaults below
  apply to UDIDs and devices without an origin.

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — local `DynamicSupervisor` override for ephemeral `Cordial.Lockdown`
      sessions (default `Cordial.WorkerSupervisor`).
    * `:timeout` — overall operation timeout in milliseconds or `:infinity`
      (default `5_000`).
    * `:transport` — optional `Cordial.Transport` module
      (default `Cordial.Transport.Socket`).
  """

  alias Cordial.{Channel, Deadline, Error, Options}

  @service_name "com.apple.mobile.diagnostics_relay"
  @default_timeout 5_000
  @goodbye_timeout 2_000
  @diagnostics_only_opts [:plane, :name, :class]

  @doc """
  Restarts the target device via `diagnostics_relay` (`Request: "Restart"`).
  """
  @spec restart(Cordial.target(), keyword()) :: :ok | {:error, Error.t()}
  def restart(target, opts \\ []) when is_list(opts) do
    action(target, "Restart", opts)
  end

  @doc """
  Shuts down the target device via `diagnostics_relay` (`Request: "Shutdown"`).
  """
  @spec shutdown(Cordial.target(), keyword()) :: :ok | {:error, Error.t()}
  def shutdown(target, opts \\ []) when is_list(opts) do
    action(target, "Shutdown", opts)
  end

  @doc """
  Puts the target device to sleep via `diagnostics_relay` (`Request: "Sleep"`).
  """
  @spec sleep(Cordial.target(), keyword()) :: :ok | {:error, Error.t()}
  def sleep(target, opts \\ []) when is_list(opts) do
    action(target, "Sleep", opts)
  end

  @doc """
  Queries the device's I/O Registry via `diagnostics_relay`
  (`Request: "IORegistry"`).

  Returns `{:ok, ioregistry_map}` extracted from `response["Diagnostics"]["IORegistry"]`
  (or `{:ok, %{}}` if `"Diagnostics"` is empty).

  ## Options

  In addition to the shared service options documented in the module doc:

    * `:plane` — IORegistry plane to traverse, sent as `"CurrentPlane"`
      (e.g. `"IODeviceTree"`, `"IOPower"`, `"IOService"`).
    * `:name` — registry entry name filter, sent as `"EntryName"`.
    * `:class` — registry entry class filter, sent as `"EntryClass"`
      (e.g. `"IOPMPowerSource"`).
  """
  @spec ioregistry(Cordial.target(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def ioregistry(target, opts \\ []) when is_list(opts) do
    timeout = fetch_timeout!(opts)

    request =
      %{"Request" => "IORegistry"}
      |> maybe_put("CurrentPlane", optional_string!(opts, :plane))
      |> maybe_put("EntryName", optional_string!(opts, :name))
      |> maybe_put("EntryClass", optional_string!(opts, :class))

    execute(target, request, opts, timeout, &parse_ioregistry_response/1)
  end

  @doc """
  Queries one or more MobileGestalt keys via `diagnostics_relay`
  (`Request: "MobileGestalt"`).

  `keys` must be a non-empty list of non-empty strings. On success, returns
  `{:ok, values}` extracted from `response["Diagnostics"]["MobileGestalt"]`
  with the protocol `"Status"` envelope key removed.

  If the device reports a non-`"Success"` status (including nested statuses
  such as `"MobileGestaltDeprecated"` on iOS 17.4+), returns
  `{:error, %Cordial.Error{reason: :diagnostics_error, detail: status}}`.
  """
  @spec mobilegestalt(Cordial.target(), [String.t()], keyword()) ::
          {:ok, map()} | {:error, Error.t()}
  def mobilegestalt(target, keys, opts \\ []) when is_list(opts) do
    unless keys != [] and valid_key_list?(keys),
      do:
        raise(
          ArgumentError,
          "expected a non-empty list of non-empty strings, got: #{inspect(keys)}"
        )

    request = %{"Request" => "MobileGestalt", "MobileGestaltKeys" => keys}
    execute(target, request, opts, fetch_timeout!(opts), &parse_mobilegestalt_response/1)
  end

  # ---------------------------------------------------------------------------
  # Request execution & teardown
  # ---------------------------------------------------------------------------

  defp action(target, request_name, opts) do
    timeout = fetch_timeout!(opts)
    execute(target, %{"Request" => request_name}, opts, timeout, &parse_action_response/1)
  end

  defp execute(target, request, opts, timeout, parser) do
    deadline = Deadline.new(timeout)

    service_opts =
      opts
      |> Keyword.drop(@diagnostics_only_opts)
      |> Keyword.put(:timeout, Deadline.remaining(deadline))

    with {:ok, channel} <- Cordial.open_service(target, @service_name, service_opts) do
      try do
        case Deadline.remaining(deadline) do
          0 ->
            {:error, Error.new(:timeout)}

          remaining ->
            case Channel.request_plist(channel, request, remaining) do
              {:ok, response} ->
                send_goodbye(channel, deadline)
                parser.(response)

              {:error, _} = err ->
                err
            end
        end
      after
        :ok = Channel.close(channel)
      end
    end
  end

  defp send_goodbye(channel, deadline) do
    _ = Channel.request_plist(channel, %{"Request" => "Goodbye"}, goodbye_timeout(deadline))
    :ok
  end

  defp goodbye_timeout(:infinity), do: @goodbye_timeout
  defp goodbye_timeout(deadline), do: min(Deadline.remaining(deadline), @goodbye_timeout)

  # ---------------------------------------------------------------------------
  # Response parsers
  # ---------------------------------------------------------------------------

  defp parse_action_response(%{"Status" => "Success"}), do: :ok

  defp parse_action_response(%{"Status" => status}) when is_binary(status) do
    {:error, Error.new(:diagnostics_error, status)}
  end

  defp parse_action_response(_other) do
    {:error, Error.new(:invalid_frame, :unexpected_diagnostics_response)}
  end

  defp parse_ioregistry_response(%{
         "Status" => "Success",
         "Diagnostics" => %{"IORegistry" => entry}
       })
       when is_map(entry) do
    {:ok, entry}
  end

  defp parse_ioregistry_response(%{"Status" => "Success", "Diagnostics" => diagnostics})
       when is_map(diagnostics) and map_size(diagnostics) == 0 do
    {:ok, %{}}
  end

  defp parse_ioregistry_response(%{"Status" => status})
       when is_binary(status) and status != "Success" do
    {:error, Error.new(:diagnostics_error, status)}
  end

  defp parse_ioregistry_response(_other) do
    {:error, Error.new(:invalid_frame, :unexpected_diagnostics_response)}
  end

  defp parse_mobilegestalt_response(%{
         "Status" => "Success",
         "Diagnostics" => %{"MobileGestalt" => mg}
       })
       when is_map(mg) do
    case Map.fetch(mg, "Status") do
      {:ok, "Success"} ->
        {:ok, Map.delete(mg, "Status")}

      {:ok, status} when is_binary(status) ->
        {:error, Error.new(:diagnostics_error, status)}

      {:ok, _other} ->
        {:error, Error.new(:invalid_frame, :unexpected_diagnostics_response)}

      :error ->
        {:ok, mg}
    end
  end

  defp parse_mobilegestalt_response(%{"Status" => status})
       when is_binary(status) and status != "Success" do
    {:error, Error.new(:diagnostics_error, status)}
  end

  defp parse_mobilegestalt_response(_other) do
    {:error, Error.new(:invalid_frame, :unexpected_diagnostics_response)}
  end

  # ---------------------------------------------------------------------------
  # Argument & option validation
  # ---------------------------------------------------------------------------

  defp fetch_timeout!(opts), do: Options.fetch_timeout!(opts, @default_timeout)

  defp optional_string!(opts, key) do
    case Keyword.get(opts, key) do
      nil -> nil
      val when is_binary(val) and byte_size(val) > 0 -> val
      invalid -> Options.invalid!(key, invalid)
    end
  end

  defp valid_key_list?([]), do: true

  defp valid_key_list?([head | tail]) when is_binary(head) and byte_size(head) > 0 do
    valid_key_list?(tail)
  end

  defp valid_key_list?(_other), do: false

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, val), do: Map.put(map, key, val)
end
