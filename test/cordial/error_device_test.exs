defmodule Cordial.ErrorDeviceTest do
  use ExUnit.Case, async: true

  alias Cordial.{Device, Error}

  describe "Cordial.Error" do
    test "constructs structured error and formats lazily" do
      err = Error.new(:lockdown_error, "PasswordProtected")
      assert %Error{reason: :lockdown_error, detail: "PasswordProtected"} = err
      assert Exception.message(err) == "lockdownd error: PasswordProtected"
    end

    test "formats reason-only error" do
      err = Error.new(:closed)
      assert Exception.message(err) == "connection closed"
    end

    test "can be raised directly" do
      assert_raise Error, "connection closed", fn ->
        raise Error.new(:closed)
      end
    end

    test "formats :disconnected and :reconnect_exhausted errors" do
      assert Exception.message(Error.new(:disconnected)) == "monitor disconnected"

      assert Exception.message(Error.new(:disconnected, Error.new(:closed))) ==
               "monitor disconnected: connection closed"

      assert Exception.message(Error.new(:reconnect_exhausted)) ==
               "monitor reconnect attempts exhausted"

      assert Exception.message(
               Error.new(:reconnect_exhausted, Error.new(:transport_error, :econnrefused))
             ) == "monitor reconnect attempts exhausted: transport error: :econnrefused"
    end

    test "formats :afc_error and :max_bytes_exceeded errors" do
      assert Exception.message(Error.new(:afc_error)) == "afc error"

      assert Exception.message(Error.new(:afc_error, :object_not_found)) ==
               "afc error: :object_not_found"

      assert Exception.message(Error.new(:afc_error, {:code, 99})) ==
               "afc error: {:code, 99}"

      assert Exception.message(Error.new(:max_bytes_exceeded)) ==
               "maximum byte limit exceeded"

      assert Exception.message(Error.new(:max_bytes_exceeded, 1024)) ==
               "maximum byte limit exceeded: 1024"
    end

    test "formats :tunnel_error errors" do
      assert Exception.message(Error.new(:tunnel_error)) == "tunnel error"

      assert Exception.message(Error.new(:tunnel_error, {:invalid_mtu, 1000})) ==
               "tunnel error: {:invalid_mtu, 1000}"
    end
  end

  describe "Cordial.Device" do
    test "from_properties parses USB device properties" do
      dev =
        Device.from_properties(7, %{
          "SerialNumber" => "00008110-00123456",
          "ConnectionType" => "USB",
          "ProductID" => 4776,
          "LocationID" => 1_048_576
        })

      assert dev == %Device{
               id: 7,
               udid: "00008110-00123456",
               connection_type: :usb,
               product_id: 4776,
               location_id: 1_048_576,
               network_address: nil
             }
    end

    test "from_properties extracts Pealist.Data network address" do
      addr = <<16, 2, 0, 0, 192, 168, 1, 10>>

      dev =
        Device.from_properties(9, %{
          "SerialNumber" => "udid-net",
          "ConnectionType" => "Network",
          "NetworkAddress" => %Pealist.Data{bytes: addr}
        })

      assert dev.connection_type == :network
      assert dev.network_address == addr
    end
  end
end
