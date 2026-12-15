defmodule Cordial.Device do
  @moduledoc """
  Represents an iOS device reported by `usbmuxd`.
  """

  use Cordial.Boundary, top_level?: true, deps: [], exports: []

  @type connection_type :: :usb | :network | String.t() | nil

  @type t :: %__MODULE__{
          id: non_neg_integer(),
          udid: String.t() | nil,
          connection_type: connection_type(),
          product_id: non_neg_integer() | nil,
          location_id: non_neg_integer() | nil,
          network_address: binary() | nil
        }

  defstruct [:id, :udid, :connection_type, :product_id, :location_id, :network_address]

  @doc """
  Builds a `%Cordial.Device{}` from a `usbmuxd` `DeviceID` and `Properties` map.
  """
  @spec from_properties(non_neg_integer(), map()) :: t()
  def from_properties(id, props) when is_integer(id) and is_map(props) do
    %__MODULE__{
      id: id,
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
