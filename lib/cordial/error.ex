defmodule Cordial.Error do
  @moduledoc """
  Structured error returned and raised by Cordial operations.

  Layers 1 and 2 construct `%Cordial.Error{}` using only structured fields
  (`:reason` and `:detail`); human-readable formatting happens lazily in
  `Exception.message/1`.
  """

  use Cordial.Boundary, top_level?: true, deps: [], exports: []

  @type reason ::
          :usbmux_error
          | :lockdown_error
          | :diagnostics_error
          | :afc_error
          | :tunnel_error
          | :xpc_error
          | :rsd_error
          | :max_bytes_exceeded
          | :device_not_found
          | :pair_record_not_found
          | :service_not_found
          | :unsupported_service
          | :invalid_udid
          | :invalid_pair_record
          | :invalid_option
          | :tls_failed
          | :not_authenticated
          | :invalid_state
          | :invalid_frame
          | :transport_error
          | :closed
          | :timeout
          | :already_started
          | :disconnected
          | :reconnect_exhausted
          | atom()

  @type t :: %__MODULE__{
          reason: reason(),
          detail: term()
        }

  defexception [:reason, :detail]

  @doc """
  Builds a `%Cordial.Error{}` with the given `reason` and optional `detail`.
  """
  @spec new(atom(), term()) :: t()
  def new(reason, detail \\ nil) when is_atom(reason) do
    %__MODULE__{reason: reason, detail: detail}
  end

  @doc """
  Normalizes a transport-level failure `reason` into a `%Cordial.Error{}`.

  `:closed` and `:timeout` map to errors with those reasons, an existing
  `%Cordial.Error{}` is returned unchanged, and any other term becomes a
  `:transport_error` with the term as `detail`.
  """
  @spec from_reason(term()) :: t()
  def from_reason(:closed), do: new(:closed)
  def from_reason(:timeout), do: new(:timeout)
  def from_reason(%__MODULE__{} = err), do: err
  def from_reason(reason), do: new(:transport_error, reason)

  @impl true
  def message(%__MODULE__{reason: reason, detail: nil}) do
    format_reason(reason)
  end

  def message(%__MODULE__{reason: :lockdown_error, detail: detail}) when is_binary(detail) do
    "lockdownd error: #{detail}"
  end

  def message(%__MODULE__{reason: :usbmux_error, detail: detail}) do
    "usbmuxd error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :afc_error, detail: detail}) do
    "afc error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :tunnel_error, detail: :smolnet_unavailable}) do
    "tunnel error: optional :smolnet dependency is not available; add {:smolnet, \"~> 0.8\"} to deps"
  end

  def message(%__MODULE__{reason: :tunnel_error, detail: :smolnet_not_started}) do
    "tunnel error: :smolnet application is not started"
  end

  def message(%__MODULE__{reason: :tunnel_error, detail: detail}) do
    "tunnel error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :xpc_error, detail: detail}) do
    "xpc error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :rsd_error, detail: detail}) do
    "rsd error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :max_bytes_exceeded, detail: detail}) do
    "maximum byte limit exceeded: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :device_not_found, detail: detail}) do
    "device not found: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :pair_record_not_found, detail: detail}) do
    "pair record not found for device: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :service_not_found, detail: detail}) do
    "service not found: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :unsupported_service, detail: detail}) do
    "unsupported service: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :tls_failed, detail: detail}) do
    "TLS upgrade failed: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :transport_error, detail: :smolnet_unavailable}) do
    "transport error: optional :smolnet dependency is not available; add {:smolnet, \"~> 0.8\"} to deps"
  end

  def message(%__MODULE__{reason: :transport_error, detail: :smolnet_not_started}) do
    "transport error: :smolnet application is not started"
  end

  def message(%__MODULE__{reason: :transport_error, detail: detail}) do
    "transport error: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :invalid_frame, detail: detail}) do
    "invalid wire frame: #{inspect(detail)}"
  end

  def message(%__MODULE__{reason: :disconnected, detail: %__MODULE__{} = err}) do
    "monitor disconnected: #{message(err)}"
  end

  def message(%__MODULE__{reason: :reconnect_exhausted, detail: %__MODULE__{} = err}) do
    "monitor reconnect attempts exhausted: #{message(err)}"
  end

  def message(%__MODULE__{reason: reason, detail: detail}) do
    "#{format_reason(reason)}: #{inspect(detail)}"
  end

  defp format_reason(:closed), do: "connection closed"
  defp format_reason(:not_authenticated), do: "lockdown session not authenticated"
  defp format_reason(:invalid_state), do: "operation not valid in current state"
  defp format_reason(:invalid_frame), do: "invalid wire frame"
  defp format_reason(:tls_failed), do: "TLS upgrade failed"
  defp format_reason(:invalid_udid), do: "missing or invalid device UDID"
  defp format_reason(:device_not_found), do: "device not found"
  defp format_reason(:pair_record_not_found), do: "pair record not found"
  defp format_reason(:service_not_found), do: "service not found"
  defp format_reason(:unsupported_service), do: "unsupported service"
  defp format_reason(:usbmux_error), do: "usbmuxd error"
  defp format_reason(:lockdown_error), do: "lockdownd error"
  defp format_reason(:afc_error), do: "afc error"
  defp format_reason(:tunnel_error), do: "tunnel error"
  defp format_reason(:xpc_error), do: "xpc error"
  defp format_reason(:rsd_error), do: "rsd error"
  defp format_reason(:max_bytes_exceeded), do: "maximum byte limit exceeded"
  defp format_reason(:transport_error), do: "transport error"
  defp format_reason(:disconnected), do: "monitor disconnected"
  defp format_reason(:reconnect_exhausted), do: "monitor reconnect attempts exhausted"
  defp format_reason(reason), do: Atom.to_string(reason)
end
