defmodule Cordial.RSD.Service do
  @moduledoc """
  Typed descriptor for a single service advertised in an iOS 17+ Remote Service
  Discovery (RSD) handshake catalogue.

  On Apple devices, `"Port"` and `"Entitlement"` live at the top level of each
  entry, while `"UsesRemoteXPC"`, `"ServiceVersion"` (or lowercase `"version"`),
  `"Features"`, and `"EncryptSocketData"` live under `"Properties"`. The
  unmodified wire map is preserved in `:raw`.
  """

  alias Cordial.Error

  @type t :: %__MODULE__{
          name: String.t(),
          port: 1..65_535,
          entitlement: String.t() | nil,
          uses_remote_xpc?: boolean(),
          service_version: integer() | nil,
          features: [String.t()] | nil,
          properties: map(),
          raw: map()
        }

  @enforce_keys [:name, :port]
  defstruct [
    :name,
    :port,
    :entitlement,
    :service_version,
    :features,
    uses_remote_xpc?: false,
    properties: %{},
    raw: %{}
  ]

  @doc """
  Parses a single `"Services"` catalogue entry returned by an RSD handshake.

  Accepts `"Port"` encoded as a decimal digit string (`"56004"`), an integer,
  or an unsigned XPC tuple `{:unsigned, port}` in `1..65_535`. Returns
  `{:error, %Cordial.Error{reason: :rsd_error}}` if the entry is not a plain
  map or has a missing or invalid port.
  """
  @spec from_wire(String.t(), term()) :: {:ok, t()} | {:error, Error.t()}
  def from_wire(name, entry) when is_binary(name) and is_map(entry) and not is_struct(entry) do
    with {:ok, port} <- parse_port(name, Map.get(entry, "Port")) do
      props = extract_map(entry, "Properties")

      {:ok,
       %__MODULE__{
         name: name,
         port: port,
         entitlement: extract_string(entry, "Entitlement"),
         uses_remote_xpc?: extract_uses_remote_xpc?(props, entry),
         service_version: extract_version(props) || extract_version(entry),
         features: extract_list(props, "Features"),
         properties: props,
         raw: entry
       }}
    end
  end

  def from_wire(name, entry) do
    {:error, Error.new(:rsd_error, {:invalid_service_entry, name, entry})}
  end

  defp extract_map(map, key) do
    case Map.get(map, key) do
      val when is_map(val) and not is_struct(val) -> val
      _other -> %{}
    end
  end

  defp extract_string(map, key) do
    case Map.get(map, key) do
      str when is_binary(str) -> str
      _other -> nil
    end
  end

  defp extract_list(map, key) do
    case Map.get(map, key) do
      list when is_list(list) ->
        if Enum.all?(list, &is_binary/1), do: list, else: nil

      _other ->
        nil
    end
  end

  defp extract_uses_remote_xpc?(props, entry) do
    case Map.fetch(props, "UsesRemoteXPC") do
      {:ok, bool} when is_boolean(bool) -> bool
      _ -> Map.get(entry, "UsesRemoteXPC") == true
    end
  end

  defp parse_port(_name, port) when is_integer(port) and port in 1..65_535, do: {:ok, port}

  defp parse_port(_name, {:unsigned, port}) when is_integer(port) and port in 1..65_535,
    do: {:ok, port}

  defp parse_port(name, port) when is_binary(port) do
    if ascii_digits?(port) do
      case Integer.parse(port) do
        {parsed, ""} when parsed in 1..65_535 -> {:ok, parsed}
        _ -> {:error, Error.new(:rsd_error, {:invalid_service_port, name, port})}
      end
    else
      {:error, Error.new(:rsd_error, {:invalid_service_port, name, port})}
    end
  end

  defp parse_port(name, port) do
    {:error, Error.new(:rsd_error, {:invalid_service_port, name, port})}
  end

  defp ascii_digits?(<<>>), do: false
  defp ascii_digits?(<<c, rest::binary>>) when c in ?0..?9, do: ascii_digits_rest?(rest)
  defp ascii_digits?(_other), do: false

  defp ascii_digits_rest?(<<>>), do: true
  defp ascii_digits_rest?(<<c, rest::binary>>) when c in ?0..?9, do: ascii_digits_rest?(rest)
  defp ascii_digits_rest?(_other), do: false

  defp extract_version(map) when is_map(map) do
    case Map.get(map, "ServiceVersion") || Map.get(map, "version") do
      n when is_integer(n) -> n
      {:unsigned, n} when is_integer(n) -> n
      _ -> nil
    end
  end
end
