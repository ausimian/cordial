defmodule Cordial.DeviceTest do
  use ExUnit.Case, async: true

  alias Cordial.Device

  defp pad_storage(bin, fill \\ 0) when byte_size(bin) <= 128 do
    padding = 128 - byte_size(bin)
    <<bin::binary, :binary.copy(<<fill>>, padding)::binary>>
  end

  defp bsd_ipv4(port, {a, b, c, d}) do
    <<16, 2, port::16-big, a, b, c, d, 0::64>>
  end

  defp linux_ipv4(port, {a, b, c, d}) do
    <<2::16-little, port::16-big, a, b, c, d, 0::64>>
  end

  defp bsd_ipv6(family, port, flowinfo, {h1, h2, h3, h4, h5, h6, h7, h8}, scope_id) do
    <<
      28,
      family,
      port::16-big,
      flowinfo::32-big,
      h1::16-big,
      h2::16-big,
      h3::16-big,
      h4::16-big,
      h5::16-big,
      h6::16-big,
      h7::16-big,
      h8::16-big,
      scope_id::32-little
    >>
  end

  defp linux_ipv6(family, port, flowinfo, {h1, h2, h3, h4, h5, h6, h7, h8}, scope_id) do
    <<
      family::16-little,
      port::16-big,
      flowinfo::32-big,
      h1::16-big,
      h2::16-big,
      h3::16-big,
      h4::16-big,
      h5::16-big,
      h6::16-big,
      h7::16-big,
      h8::16-big,
      scope_id::32-little
    >>
  end

  describe "parse_network_address/1 with IPv4" do
    test "decodes BSD/macOS sockaddr_in from literal bytes and padded buffers" do
      # sin_len=16, AF_INET=2, port=62078 (0xF27E), 192.168.1.42, sin_zero[8]
      raw =
        <<0x10, 0x02, 0xF2, 0x7E, 0xC0, 0xA8, 0x01, 0x2A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00>>

      expected = {:ok, %{family: :inet, addr: {192, 168, 1, 42}, port: 62_078}}

      assert byte_size(raw) == 16
      assert Device.parse_network_address(raw) == expected
      assert Device.parse_network_address(pad_storage(raw)) == expected
      assert Device.parse_network_address(pad_storage(raw, 0xAA)) == expected
    end

    test "decodes Linux/Windows sockaddr_in from literal bytes and padded buffers" do
      # AF_INET=2 (LE), port=45123 (0xB043), 10.0.2.15, non-zero sin_zero[8]
      raw =
        <<0x02, 0x00, 0xB0, 0x43, 0x0A, 0x00, 0x02, 0x0F, 0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02,
          0x03, 0x04>>

      expected = {:ok, %{family: :inet, addr: {10, 0, 2, 15}, port: 45_123}}

      assert byte_size(raw) == 16
      assert Device.parse_network_address(raw) == expected
      assert Device.parse_network_address(pad_storage(raw)) == expected
      assert Device.parse_network_address(pad_storage(raw, 0x55)) == expected
    end
  end

  describe "parse_network_address/1 with IPv6" do
    test "decodes literal macOS 128-byte sockaddr_in6 buffer with non-zero trailing bytes" do
      # sin6_len=28 (0x1C), AF_INET6=30 (0x1E), port=62078 (0xF27E),
      # flowinfo=0x00012345 (BE), fe80::412:34ff:fe56:789a, scope_id=14 (0x0E LE)
      raw =
        <<0x1C, 0x1E, 0xF2, 0x7E, 0x00, 0x01, 0x23, 0x45, 0xFE, 0x80, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x04, 0x12, 0x34, 0xFF, 0xFE, 0x56, 0x78, 0x9A, 0x0E, 0x00, 0x00, 0x00,
          :binary.copy(<<0xFF>>, 100)::binary>>

      assert byte_size(raw) == 128

      assert Device.parse_network_address(raw) ==
               {:ok,
                %{
                  family: :inet6,
                  addr: {0xFE80, 0, 0, 0, 0x0412, 0x34FF, 0xFE56, 0x789A},
                  port: 62_078,
                  flowinfo: 0x012345,
                  scope_id: 14
                }}
    end

    test "decodes macOS, FreeBSD, and OpenBSD/NetBSD sockaddr_in6 (exact and 128-byte padded)" do
      addr = {0xFE80, 0, 0, 0, 0x0412, 0x34FF, 0xFE56, 0x789A}

      expected =
        {:ok, %{family: :inet6, addr: addr, port: 62_078, flowinfo: 0x012345, scope_id: 14}}

      for family <- [30, 28, 24] do
        raw = bsd_ipv6(family, 62_078, 0x012345, addr, 14)

        assert byte_size(raw) == 28
        assert Device.parse_network_address(raw) == expected
        assert Device.parse_network_address(pad_storage(raw)) == expected
      end
    end

    test "decodes Linux and Windows sockaddr_in6 (exact and 128-byte padded)" do
      addr = {0xFE80, 0, 0, 0, 0, 0, 0, 1}

      expected =
        {:ok, %{family: :inet6, addr: addr, port: 8080, flowinfo: 0x0ABCDE, scope_id: 0x01020304}}

      for family <- [10, 23] do
        raw = linux_ipv6(family, 8080, 0x0ABCDE, addr, 0x01020304)

        assert byte_size(raw) == 28
        assert Device.parse_network_address(raw) == expected
        assert Device.parse_network_address(pad_storage(raw)) == expected
      end
    end

    test "masks IPv6 sin6_flowinfo to the 20-bit flow label for :socket.sockaddr_in6()" do
      addr = {0x2001, 0x0DB8, 0, 0, 0, 0, 0, 1}
      raw = bsd_ipv6(30, 443, 0x12345678, addr, 7)

      assert {:ok, %{flowinfo: 0x045678, scope_id: 7, port: 443, addr: ^addr, family: :inet6}} =
               Device.parse_network_address(raw)
    end
  end

  describe "parse_network_address/1 with %Cordial.Device{}" do
    test "decodes network device address" do
      addr = {0xFE80, 0, 0, 0, 0, 0, 0, 0x0042}
      raw = pad_storage(bsd_ipv6(30, 0, 0, addr, 11))

      device =
        Device.from_properties(3, %{
          "SerialNumber" => "udid-wifi",
          "ConnectionType" => "Network",
          "NetworkAddress" => %Pealist.Data{bytes: raw}
        })

      assert Device.parse_network_address(device) ==
               {:ok, %{family: :inet6, addr: addr, port: 0, flowinfo: 0, scope_id: 11}}
    end

    test "returns :error for USB and network devices with nil network_address" do
      usb_device =
        Device.from_properties(1, %{
          "SerialNumber" => "udid-usb",
          "ConnectionType" => "USB"
        })

      network_device =
        Device.from_properties(2, %{
          "SerialNumber" => "udid-net-nil",
          "ConnectionType" => "Network"
        })

      assert Device.parse_network_address(usb_device) == :error
      assert Device.parse_network_address(network_device) == :error
    end
  end

  describe "parse_network_address/1 error cases" do
    test "returns :error for nil and empty or short binaries" do
      assert Device.parse_network_address(nil) == :error
      assert Device.parse_network_address(<<>>) == :error
      assert Device.parse_network_address(<<16>>) == :error
    end

    test "returns :error for truncated IPv4 and IPv6 buffers" do
      bsd_v4 = bsd_ipv4(1234, {127, 0, 0, 1})
      linux_v4 = linux_ipv4(1234, {127, 0, 0, 1})
      bsd_v6 = bsd_ipv6(30, 1234, 0, {0, 0, 0, 0, 0, 0, 0, 1}, 1)
      linux_v6 = linux_ipv6(10, 1234, 0, {0, 0, 0, 0, 0, 0, 0, 1}, 1)

      assert Device.parse_network_address(binary_part(bsd_v4, 0, 15)) == :error
      assert Device.parse_network_address(binary_part(linux_v4, 0, 15)) == :error
      assert Device.parse_network_address(binary_part(bsd_v6, 0, 27)) == :error
      assert Device.parse_network_address(binary_part(linux_v6, 0, 27)) == :error
    end

    test "returns :error for wrong BSD sa_len" do
      wrong_v4 = <<15, 2, 0, 0, 192, 168, 1, 1, 0::64>>
      wrong_v6 = <<27, 30, 0::208>>

      assert Device.parse_network_address(wrong_v4) == :error
      assert Device.parse_network_address(wrong_v6) == :error
      assert Device.parse_network_address(pad_storage(wrong_v4)) == :error
      assert Device.parse_network_address(pad_storage(wrong_v6)) == :error
    end

    test "returns :error for unknown address family and zeroed sockaddr_storage" do
      assert Device.parse_network_address(<<0::1024>>) == :error
      assert Device.parse_network_address(pad_storage(<<16, 1, 0::112>>)) == :error
      assert Device.parse_network_address(pad_storage(<<28, 31, 0::208>>)) == :error
      assert Device.parse_network_address(pad_storage(<<99::16-little, 0::208>>)) == :error
    end

    test "raises FunctionClauseError for invalid types and non-byte-aligned bitstrings" do
      assert_raise FunctionClauseError, fn -> Device.parse_network_address(:not_a_binary) end
      assert_raise FunctionClauseError, fn -> Device.parse_network_address(<<1::3>>) end
    end
  end
end
