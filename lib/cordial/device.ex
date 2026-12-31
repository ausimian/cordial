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

  @doc """
  Decodes raw `usbmuxd` `NetworkAddress` (`struct sockaddr_storage`) bytes into
  an OTP `:socket` address map.

  Accepts a `%Cordial.Device{}`, a raw binary, or `nil`. Returns
  `{:ok, :socket.sockaddr_in() | :socket.sockaddr_in6()}` on success, or bare
  `:error` for `nil`, truncated binaries, wrong BSD `sa_len` values, or
  unrecognized address families. It returns bare `:error` rather than
  `{:error, %Cordial.Error{}}` to keep `Cordial.Device` at Layer 0 with
  `deps: []`. Invalid argument types, including non-byte-aligned bitstrings,
  raise `FunctionClauseError`.

  Supported host wire layouts (exact-length or padded buffers such as 128-byte
  `struct sockaddr_storage`; `sin_zero` and trailing bytes are ignored):

    * BSD/macOS (`uint8_t sa_len; uint8_t sa_family;`):
      * `AF_INET` (`len = 16`, `family = 2`, minimum 16 bytes)
      * `AF_INET6` (`len = 28`, `family` in `[24, 28, 30]` for
        OpenBSD/NetBSD, FreeBSD/DragonFlyBSD, and macOS, minimum 28 bytes)
    * Linux/Windows (`uint16_t sa_family;` little-endian):
      * `AF_INET` (`family = 2`, minimum 16 bytes)
      * `AF_INET6` (`family` in `[10, 23]` for Linux and Windows,
        minimum 28 bytes)

  Assumes little-endian `usbmuxd` host byte order for `sa_family`
  (Linux/Windows) and `sin6_scope_id`. `sin_port`, `sin6_port`,
  `sin6_flowinfo`, and `sin6_addr` are decoded in network byte order
  (big-endian). For IPv6, `flowinfo` keeps the lower 20-bit flow label
  (`0x000FFFFF` mask) to match `:socket.sockaddr_in6()`.

  Note: when communicating with a remote `usbmuxd` over TCP, any returned IPv6
  `scope_id` is an interface index local to the `usbmuxd` host, not the
  calling BEAM host.
  """
  @spec parse_network_address(t() | binary() | nil) ::
          {:ok, :socket.sockaddr_in() | :socket.sockaddr_in6()} | :error
  def parse_network_address(%__MODULE__{network_address: address}),
    do: parse_network_address(address)

  def parse_network_address(nil), do: :error

  # BSD/macOS sockaddr_in: uint8_t sin_len (16), uint8_t sin_family (AF_INET = 2)
  def parse_network_address(<<16, 2, body::binary-size(14), _rest::binary>>),
    do: decode_ipv4(body)

  # Linux/Windows sockaddr_in: uint16_t sin_family (AF_INET = 2, little-endian)
  def parse_network_address(<<2, 0, body::binary-size(14), _rest::binary>>),
    do: decode_ipv4(body)

  # BSD/macOS sockaddr_in6: uint8_t sin6_len (28), uint8_t sin6_family
  # (OpenBSD/NetBSD = 24, FreeBSD/DragonFlyBSD = 28, macOS = 30)
  def parse_network_address(<<28, family, body::binary-size(26), _rest::binary>>)
      when family in [24, 28, 30],
      do: decode_ipv6(body)

  # Linux/Windows sockaddr_in6: uint16_t sin6_family (little-endian)
  # (Linux = 10, Windows = 23)
  def parse_network_address(<<family::16-little, body::binary-size(26), _rest::binary>>)
      when family in [10, 23],
      do: decode_ipv6(body)

  def parse_network_address(address) when is_binary(address), do: :error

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

  defp decode_ipv4(<<port::16-big, a, b, c, d, _pad::binary-size(8)>>) do
    {:ok, %{family: :inet, addr: {a, b, c, d}, port: port}}
  end

  defp decode_ipv6(<<
         port::16-big,
         _flow_hi::12,
         flowinfo::20-big,
         h1::16-big,
         h2::16-big,
         h3::16-big,
         h4::16-big,
         h5::16-big,
         h6::16-big,
         h7::16-big,
         h8::16-big,
         scope_id::32-little
       >>) do
    {:ok,
     %{
       family: :inet6,
       addr: {h1, h2, h3, h4, h5, h6, h7, h8},
       port: port,
       flowinfo: flowinfo,
       scope_id: scope_id
     }}
  end
end
