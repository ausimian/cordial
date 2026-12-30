defmodule Cordial.Usbmux do
  @moduledoc false

  # Internal Layer 3 `usbmuxd` stateless client and tunnel connector.
  # Shared by `Cordial` and `Cordial.Lockdown` without introducing a module cycle.

  alias Cordial.{Channel, Deadline, Device, Error, Options}
  alias Cordial.Transport.Socket
  alias Cordial.Wire.MuxFrame

  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024
  @request_tag 1
  @pair_record_enoent 2

  @doc false
  @spec list_devices(keyword()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def list_devices(opts \\ []) when is_list(opts) do
    cfg = parse_opts!(opts)
    origin = Map.take(cfg, [:endpoint, :transport])

    with {:ok, response} <- one_shot_request(base_request("ListDevices"), cfg) do
      parse_device_list(response, origin)
    end
  end

  @doc false
  @spec device(String.t(), keyword()) :: {:ok, Device.t()} | {:error, Error.t()}
  def device(udid, opts \\ [])

  def device(udid, opts) when is_binary(udid) and is_list(opts) do
    with {:ok, devices} <- list_devices(opts) do
      select_device(devices, udid)
    end
  end

  defp select_device(devices, udid) do
    matches = Enum.filter(devices, &(&1.udid == udid))

    case Enum.find(matches, &(&1.connection_type == :usb)) || List.first(matches) do
      %Device{} = found -> {:ok, found}
      nil -> {:error, Error.new(:device_not_found, udid)}
    end
  end

  @doc false
  @spec resolve_device(Device.t() | String.t(), keyword()) ::
          {:ok, Device.t()} | {:error, Error.t()}
  def resolve_device(%Device{id: id} = dev, opts)
      when is_integer(id) and id >= 0 and is_list(opts) do
    {:ok, dev}
  end

  def resolve_device(udid, opts) when is_binary(udid) and is_list(opts) do
    device(udid, opts)
  end

  def resolve_device(invalid, opts) when is_list(opts) do
    raise ArgumentError, "invalid target: #{inspect(invalid)}"
  end

  @doc false
  @spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def read_buid(opts \\ []) when is_list(opts) do
    with {:ok, response} <- one_shot_request(base_request("ReadBUID"), parse_opts!(opts)) do
      case response do
        %{"BUID" => buid} when is_binary(buid) ->
          {:ok, buid}

        %{"MessageType" => "Result", "Number" => code} when is_integer(code) ->
          {:error, Error.new(:usbmux_error, MuxFrame.result_reason(code))}

        _other ->
          {:error, Error.new(:invalid_frame, :unexpected_buid_response)}
      end
    end
  end

  @doc false
  @spec read_pair_record(String.t(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def read_pair_record(udid, opts \\ [])

  def read_pair_record("", opts) when is_list(opts) do
    {:error, Error.new(:pair_record_not_found, "")}
  end

  def read_pair_record(udid, opts) when is_binary(udid) and is_list(opts) do
    payload =
      base_request("ReadPairRecord")
      |> Map.put("PairRecordID", udid)

    with {:ok, response} <- one_shot_request(payload, parse_opts!(opts)) do
      parse_pair_record_response(response, udid)
    end
  end

  @doc false
  @spec connect(Device.t() | String.t(), :inet.port_number(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def connect(target, port, opts \\ [])

  def connect(target, port, opts)
      when is_integer(port) and port >= 1 and port <= 65_535 and is_list(opts) do
    opts = bind_route!(target, opts)
    cfg = parse_opts!(opts)
    deadline = Deadline.new(cfg.timeout)

    with {:ok, %Device{id: device_id}} <-
           resolve_device(target, Keyword.put(opts, :timeout, Deadline.remaining(deadline))),
         {:ok, request} <- encode_request(connect_request(device_id, port)),
         {:ok, sock} <- open_socket(cfg.transport, cfg.endpoint, Deadline.remaining(deadline)) do
      channel = Channel.new(cfg.transport, sock, false)

      Channel.close_on_error(channel, fn ->
        establish_tunnel(channel, cfg, request, deadline)
      end)
    end
  end

  defp establish_tunnel(channel, cfg, request, deadline) do
    with {:ok, response} <- mux_request(cfg, channel.socket, request, deadline),
         :ok <- parse_connect_response(response) do
      {:ok, channel}
    end
  end

  @doc false
  @spec upgrade_tls(Channel.t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def upgrade_tls(%Channel{ssl?: true}, _credentials, _timeout) do
    {:error, Error.new(:tls_failed, :already_tls)}
  end

  def upgrade_tls(%Channel{transport: transport, socket: sock, ssl?: false} = ch, creds, timeout) do
    case transport.upgrade_tls(sock, creds, timeout) do
      {:ok, tls_sock} -> {:ok, %{ch | socket: tls_sock, ssl?: true}}
      {:error, %Error{} = err} -> {:error, err}
      {:error, reason} -> {:error, Error.new(:tls_failed, reason)}
    end
  end

  # ---------------------------------------------------------------------------
  # Wire request helpers
  # ---------------------------------------------------------------------------

  # Lockdown already owns the passive socket. Use the same exact-length
  # reads and validation as the one-shot client without connecting again.
  @doc false
  def lockdown_request(%{target: %Device{id: id}} = cfg, sock, deadline) do
    with {:ok, response} <- request_on(cfg.transport, sock, connect_request(id, 62_078), deadline) do
      parse_connect_response(response)
    end
  end

  def lockdown_request(cfg, sock, deadline) do
    origin = Map.take(cfg, [:endpoint, :transport])

    with {:ok, response} <- request_on(cfg.transport, sock, base_request("ListDevices"), deadline),
         {:ok, devices} <- parse_device_list(response, origin) do
      select_device(devices, cfg.target)
    end
  end

  defp request_on(transport, sock, payload, deadline) do
    cfg = %{transport: transport, max_frame_size: @default_max_frame_size}
    with {:ok, request} <- encode_request(payload), do: mux_request(cfg, sock, request, deadline)
  end

  defp one_shot_request(payload, cfg) do
    deadline = Deadline.new(cfg.timeout)

    with {:ok, request} <- encode_request(payload),
         {:ok, sock} <- open_socket(cfg.transport, cfg.endpoint, Deadline.remaining(deadline)) do
      try do
        mux_request(cfg, sock, request, deadline)
      after
        :ok = cfg.transport.close(sock)
      end
    end
  end

  # Encoded before the socket is opened, so malformed input is reported as
  # :invalid_frame without attempting any I/O.
  defp encode_request(payload), do: MuxFrame.encode_plist(@request_tag, payload)

  defp connect_request(device_id, port) do
    base_request("Connect")
    |> Map.put("DeviceID", device_id)
    |> Map.put("PortNumber", MuxFrame.swap16(port))
  end

  # Sends one encoded request and reads exactly one reply frame. Never closes
  # `sock`: `one_shot_request/2` closes it, `connect/3` keeps it as the tunnel.
  defp mux_request(cfg, sock, request, deadline) do
    with :ok <- send_raw(cfg.transport, sock, request, Deadline.remaining(deadline)),
         {:ok, %{tag: @request_tag, payload: response}} <-
           recv_mux_frame(cfg.transport, sock, cfg.max_frame_size, deadline) do
      {:ok, response}
    else
      {:ok, %{tag: _other_tag}} ->
        {:error, Error.new(:invalid_frame, :unexpected_mux_tag)}

      {:error, err} ->
        {:error, err}
    end
  end

  # Exact-length header + payload read so we never over-read bytes belonging
  # to a tunneled device service after `Connect` succeeds.
  defp recv_mux_frame(transport, sock, max_frame_size, deadline) do
    header_size = MuxFrame.header_size()

    with {:ok,
          <<size::unsigned-little-32, version::unsigned-little-32, message::unsigned-little-32,
            tag::unsigned-little-32>>} <-
           recv_raw(transport, sock, header_size, Deadline.remaining(deadline)),
         {:ok, payload_size} <- validate_mux_size(size, header_size, max_frame_size),
         {:ok, payload} <- recv_mux_payload(transport, sock, payload_size, deadline) do
      MuxFrame.decode_raw_plist({version, message, tag, payload})
    end
  end

  defp validate_mux_size(size, header_size, _max) when size < header_size do
    {:error, Error.new(:invalid_frame, :size_too_small)}
  end

  defp validate_mux_size(size, _header_size, max) when size > max do
    {:error, Error.new(:invalid_frame, :frame_too_large)}
  end

  defp validate_mux_size(size, header_size, _max), do: {:ok, size - header_size}

  defp recv_mux_payload(_transport, _sock, 0, _deadline), do: {:ok, <<>>}

  defp recv_mux_payload(transport, sock, payload_size, deadline) do
    recv_raw(transport, sock, payload_size, Deadline.remaining(deadline))
  end

  # ---------------------------------------------------------------------------
  # Response parsers
  # ---------------------------------------------------------------------------

  defp parse_connect_response(%{"MessageType" => "Result", "Number" => 0}), do: :ok

  defp parse_connect_response(%{"MessageType" => "Result", "Number" => code})
       when is_integer(code) do
    {:error, Error.new(:usbmux_error, MuxFrame.result_reason(code))}
  end

  defp parse_connect_response(_other) do
    {:error, Error.new(:invalid_frame, :unexpected_connect_response)}
  end

  defp parse_device_list(%{"DeviceList" => list}, origin) when is_list(list) do
    parse_device_entries(list, origin, [])
  end

  defp parse_device_list(%{"MessageType" => "Result", "Number" => code}, _origin)
       when is_integer(code) do
    {:error, Error.new(:usbmux_error, MuxFrame.result_reason(code))}
  end

  defp parse_device_list(_other, _origin) do
    {:error, Error.new(:invalid_frame, :unexpected_device_list)}
  end

  defp parse_device_entries([], _origin, acc), do: {:ok, Enum.reverse(acc)}

  defp parse_device_entries([%{"DeviceID" => id, "Properties" => props} | rest], origin, acc)
       when is_integer(id) and id >= 0 and is_map(props) do
    parse_device_entries(rest, origin, [Device.from_properties(id, props, origin) | acc])
  end

  defp parse_device_entries(_invalid, _origin, _acc) do
    {:error, Error.new(:invalid_frame, :unexpected_device_list)}
  end

  defp parse_pair_record_response(%{"PairRecordData" => data}, _udid) do
    case extract_binary(data) do
      {:ok, bytes} ->
        case Pealist.decode(bytes) do
          {:ok, record} when is_map(record) ->
            {:ok, record}

          {:ok, _other} ->
            {:error, Error.new(:invalid_frame, :unexpected_pair_record)}

          {:error, reason} ->
            {:error, Error.new(:invalid_frame, {:plist_decode, reason})}
        end

      :error ->
        {:error, Error.new(:invalid_frame, :unexpected_pair_record)}
    end
  end

  defp parse_pair_record_response(
         %{"MessageType" => "Result", "Number" => @pair_record_enoent},
         udid
       ) do
    {:error, Error.new(:pair_record_not_found, udid)}
  end

  defp parse_pair_record_response(%{"MessageType" => "Result", "Number" => code}, _udid)
       when is_integer(code) do
    {:error, Error.new(:usbmux_error, MuxFrame.result_reason(code))}
  end

  defp parse_pair_record_response(_other, _udid) do
    {:error, Error.new(:invalid_frame, :unexpected_pair_record)}
  end

  defp extract_binary(%Pealist.Data{bytes: bytes}) when is_binary(bytes), do: {:ok, bytes}
  defp extract_binary(bytes) when is_binary(bytes), do: {:ok, bytes}
  defp extract_binary(_other), do: :error

  # ---------------------------------------------------------------------------
  # Options & transport wrappers
  # ---------------------------------------------------------------------------

  @doc false
  def bind_route!(%Device{origin: origin}, opts) when not is_nil(origin) do
    validate_route!(origin, Options.keyword!(opts))
    Keyword.merge(opts, endpoint: origin.endpoint, transport: origin.transport)
  end

  def bind_route!(_target, opts), do: opts

  @doc false
  def validate_route!(route, opts) do
    Enum.each([endpoint: route.endpoint, transport: route.transport], fn {key, expected} ->
      case Keyword.fetch(opts, key) do
        {:ok, value} when value !== expected -> Options.invalid!(key, value)
        _ -> :ok
      end
    end)
  end

  defp parse_opts!(opts) do
    opts = Options.keyword!(opts)
    transport = Keyword.get(opts, :transport, Socket)
    max_frame_size = Keyword.get(opts, :max_frame_size, @default_max_frame_size)

    unless is_atom(transport) and transport != nil,
      do: Options.invalid!(:transport, transport)

    unless is_integer(max_frame_size) and max_frame_size >= MuxFrame.header_size(),
      do: Options.invalid!(:max_frame_size, max_frame_size)

    %{
      endpoint: Keyword.get(opts, :endpoint, Socket.default_endpoint()),
      transport: transport,
      timeout: Options.fetch_timeout!(opts, @default_timeout),
      max_frame_size: max_frame_size
    }
  end

  defp open_socket(transport, endpoint, timeout) do
    case transport.connect(endpoint, timeout) do
      {:ok, sock} -> {:ok, sock}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp send_raw(transport, sock, payload, timeout) do
    case transport.send(sock, payload, timeout) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp recv_raw(transport, sock, length, timeout) do
    case transport.recv(sock, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp base_request(type) do
    %{
      "MessageType" => type,
      "ProgName" => "cordial",
      "ClientVersionString" => "cordial"
    }
  end
end
