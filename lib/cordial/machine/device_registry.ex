defmodule Cordial.Machine.DeviceRegistry do
  @moduledoc """
  Pure state fold over `usbmuxd` `Attached` and `Detached` device events.
  """

  alias Cordial.Device

  @type t :: %__MODULE__{
          devices: %{optional(non_neg_integer()) => Device.t()}
        }

  defstruct devices: %{}

  @doc """
  Creates an empty device registry.
  """
  @spec new() :: t()
  def new, do: %__MODULE__{devices: %{}}

  @doc """
  Inserts or updates a `%Cordial.Device{}` keyed by its `usbmuxd` device ID.
  """
  @spec attach(t(), Device.t()) :: t()
  def attach(%__MODULE__{devices: devices} = reg, %Device{id: id} = device) when is_integer(id) do
    %{reg | devices: Map.put(devices, id, device)}
  end

  @doc """
  Removes the device with `device_id` from the registry, returning
  `{removed_device_or_nil, next_registry}`.
  """
  @spec detach(t(), non_neg_integer()) :: {Device.t() | nil, t()}
  def detach(%__MODULE__{devices: devices} = reg, device_id) when is_integer(device_id) do
    {removed, rest} = Map.pop(devices, device_id)
    {removed, %{reg | devices: rest}}
  end

  @doc """
  Applies a decoded `usbmuxd` event plist map (`Attached` / `Detached`).
  """
  @spec apply_event(t(), term(), Device.origin() | nil) ::
          {:attached, Device.t(), t()}
          | {:detached, Device.t() | nil, t()}
          | {:ignore, t()}
  def apply_event(reg, event, origin \\ nil)

  def apply_event(%__MODULE__{} = reg, %{"MessageType" => msg_type} = event, origin) do
    cond do
      msg_type == "Attached" ->
        case event do
          %{"DeviceID" => id, "Properties" => props} when is_integer(id) and is_map(props) ->
            device = Device.from_properties(id, props, origin)
            {:attached, device, attach(reg, device)}

          _ ->
            {:ignore, reg}
        end

      msg_type == "Detached" ->
        case event do
          %{"DeviceID" => id} when is_integer(id) ->
            {removed, next_reg} = detach(reg, id)
            {:detached, removed, next_reg}

          _ ->
            {:ignore, reg}
        end

      true ->
        {:ignore, reg}
    end
  end

  def apply_event(%__MODULE__{} = reg, _other, _origin), do: {:ignore, reg}

  @doc """
  Looks up a device by its `usbmuxd` `device_id`.
  """
  @spec get(t(), non_neg_integer()) :: {:ok, Device.t()} | :error
  def get(%__MODULE__{devices: devices}, device_id) when is_integer(device_id) do
    Map.fetch(devices, device_id)
  end

  @doc """
  Finds a device by its UDID (`SerialNumber`).
  """
  @spec find_by_udid(t(), String.t()) :: {:ok, Device.t()} | :error
  def find_by_udid(%__MODULE__{devices: devices}, udid) when is_binary(udid) do
    find_udid(:maps.values(devices), udid)
  end

  @doc """
  Returns all currently tracked devices.
  """
  @spec list(t()) :: [Device.t()]
  def list(%__MODULE__{devices: devices}), do: :maps.values(devices)

  defp find_udid([], _udid), do: :error
  defp find_udid([%Device{udid: udid} = dev | _rest], udid), do: {:ok, dev}
  defp find_udid([_other | rest], udid), do: find_udid(rest, udid)
end
