defmodule Cordial.Device do
  @moduledoc """
  Represents one attachment reported by `usbmuxd`.

  Discovery and `Cordial.Monitor` record the usbmuxd endpoint and transport.
  Connections reuse that route without another lookup. Use the device only
  on the node that discovered it. Pass its UDID for fresh discovery elsewhere.
  Conflicting `:endpoint` or `:transport` options raise `ArgumentError`.
  Hand-built devices without an origin use the supplied options or the defaults.

  Device IDs can be reused. After a detach or daemon restart, look up the UDID
  again on the intended endpoint before opening another connection.
  """

  use Cordial.Boundary, top_level?: true, deps: [], exports: []

  @type connection_type :: :usb | :network | String.t() | nil

  @type origin :: %{endpoint: term(), transport: module()}

  @type t :: %__MODULE__{
          id: non_neg_integer(),
          origin: origin() | nil,
          udid: String.t() | nil,
          connection_type: connection_type(),
          product_id: non_neg_integer() | nil,
          location_id: non_neg_integer() | nil,
          network_address: binary() | nil
        }

  defstruct [:id, :origin, :udid, :connection_type, :product_id, :location_id, :network_address]

  @doc """
  Builds a `%Cordial.Device{}` from a `usbmuxd` `DeviceID` and `Properties` map.
  """
  @spec from_properties(non_neg_integer(), map(), origin() | nil) :: t()
  def from_properties(id, props, origin \\ nil) when is_integer(id) and is_map(props) do
    %__MODULE__{
      id: id,
      origin: origin,
      udid: Map.get(props, "SerialNumber"),
      connection_type: parse_connection_type(Map.get(props, "ConnectionType")),
      product_id: Map.get(props, "ProductID"),
      location_id: Map.get(props, "LocationID"),
      network_address: extract_network_address(Map.get(props, "NetworkAddress"))
    }
  end

  defp parse_connection_type(type) do
    cond do
      type == "USB" -> :usb
      type == "Network" -> :network
      true -> type
    end
  end

  defp extract_network_address(%{__struct__: Pealist.Data, bytes: bytes}) when is_binary(bytes),
    do: bytes

  defp extract_network_address(bytes) when is_binary(bytes), do: bytes
  defp extract_network_address(_), do: nil
end
