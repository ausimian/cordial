defmodule Cordial.Usbmux do
  @moduledoc false

  # Internal Layer 3 `usbmuxd` stateless client and tunnel connector.
  # Shared by `Cordial` and `Cordial.Lockdown` without introducing a module cycle.

  alias Cordial.{Channel, Device, Error}
  alias Cordial.Machine.Connect
  alias Cordial.Transport.Socket
  alias Cordial.Wire.MuxFrame

  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024
  @request_tag 1
  @pair_record_enoent 2

  @doc false
  @spec list_devices(keyword()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def list_devices(opts \\ []) when is_list(opts) do
    payload = base_request("ListDevices")

    with {:ok, response} <- one_shot_request(payload, opts) do
      parse_device_list(response)
    end
  end

  @doc false
  @spec device(String.t(), keyword()) :: {:ok, Device.t()} | {:error, Error.t()}
  def device(udid, opts \\ [])

  def device(udid, opts) when is_binary(udid) and byte_size(udid) > 0 and is_list(opts) do
    with {:ok, devices} <- list_devices(opts) do
      matches = Enum.filter(devices, &(&1.udid == udid))

      case Enum.find(matches, &(&1.connection_type == :usb)) || List.first(matches) do
        %Device{} = found -> {:ok, found}
        nil -> {:error, Error.new(:device_not_found, udid)}
      end
    end
  end

  def device(udid, opts) when is_list(opts) do
    {:error, Error.new(:device_not_found, udid)}
  end

  def device(_udid, opts) do
    {:error, Error.new(:invalid_option, opts)}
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

  def resolve_device(_target, opts) when not is_list(opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  def resolve_device(invalid, _opts) do
    {:error, Error.new(:invalid_target, invalid)}
  end

  @doc false
  @spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def read_buid(opts \\ []) when is_list(opts) do
    payload = base_request("ReadBUID")

    with {:ok, response} <- one_shot_request(payload, opts) do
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

  def read_pair_record(udid, opts)
      when is_binary(udid) and byte_size(udid) > 0 and is_list(opts) do
    payload =
      base_request("ReadPairRecord")
      |> Map.put("PairRecordID", udid)

    with {:ok, response} <- one_shot_request(payload, opts) do
      parse_pair_record_response(response, udid)
    end
  end

  def read_pair_record(udid, opts) when is_list(opts) do
    {:error, Error.new(:pair_record_not_found, udid)}
  end

  def read_pair_record(_udid, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc false
  @spec connect(Device.t() | String.t(), :inet.port_number(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def connect(target, port, opts \\ [])

  def connect(target, port, opts)
      when is_integer(port) and port >= 1 and port <= 65_535 and is_list(opts) do
    with {:ok, cfg} <- parse_opts(opts),
         deadline = make_deadline(cfg.timeout),
         {:ok, %Device{id: device_id}} <-
           resolve_device(target, Keyword.put(opts, :timeout, remaining_timeout(deadline))),
         {:ok, sock} <- open_socket(cfg.transport, cfg.endpoint, remaining_timeout(deadline)) do
      case run_connect_handshake(cfg, sock, device_id, port, deadline) do
        :ok ->
          {:ok, Channel.new(cfg.transport, sock, false)}

        {:error, err} ->
          :ok = cfg.transport.close(sock)
          {:error, err}
      end
    end
  end

  def connect(_target, port, opts) when is_list(opts) do
    {:error, Error.new(:invalid_option, {:port, port})}
  end

  def connect(_target, _port, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc false
  @spec upgrade_tls(Channel.t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def upgrade_tls(%Channel{ssl?: true}, _credentials, _timeout) do
    {:error, Error.new(:tls_failed, :already_tls)}
  end

  def upgrade_tls(%Channel{transport: Socket, socket: sock, ssl?: false} = ch, creds, timeout) do
    case Socket.upgrade_tls(sock, creds, timeout) do
      {:ok, tls_sock} -> {:ok, %{ch | socket: tls_sock, ssl?: true}}
      {:error, %Error{} = err} -> {:error, err}
      {:error, reason} -> {:error, Error.new(:tls_failed, reason)}
    end
  end

  def upgrade_tls(%Channel{transport: transport, socket: sock, ssl?: false} = ch, creds, _timeout) do
    case transport.upgrade_tls(sock, creds) do
      {:ok, tls_sock} -> {:ok, %{ch | socket: tls_sock, ssl?: true}}
      {:error, %Error{} = err} -> {:error, err}
      {:error, reason} -> {:error, Error.new(:tls_failed, reason)}
    end
  end

  @doc false
  @spec validate_timeout(term()) :: {:ok, timeout()} | {:error, Error.t()}
  def validate_timeout(:infinity), do: {:ok, :infinity}

  def validate_timeout(timeout) when is_integer(timeout) and timeout >= 0 do
    {:ok, timeout}
  end

  def validate_timeout(timeout) do
    {:error, Error.new(:invalid_option, {:timeout, timeout})}
  end

  @doc false
  @spec make_deadline(timeout()) :: :infinity | integer()
  def make_deadline(:infinity), do: :infinity
  def make_deadline(timeout), do: System.monotonic_time(:millisecond) + timeout

  @doc false
  @spec remaining_timeout(:infinity | integer()) :: timeout()
  def remaining_timeout(:infinity), do: :infinity

  def remaining_timeout(deadline) do
    max(deadline - System.monotonic_time(:millisecond), 0)
  end

  # ---------------------------------------------------------------------------
  # Wire request / Connect handshake helpers
  # ---------------------------------------------------------------------------

  defp one_shot_request(payload, opts) do
    with {:ok, cfg} <- parse_opts(opts),
         deadline = make_deadline(cfg.timeout),
         {:ok, encoded} <- MuxFrame.encode_plist(@request_tag, payload),
         {:ok, sock} <- open_socket(cfg.transport, cfg.endpoint, remaining_timeout(deadline)) do
      try do
        with :ok <- send_raw(cfg.transport, sock, encoded),
             {:ok, %{tag: @request_tag, payload: response}} <-
               recv_mux_frame(cfg.transport, sock, cfg.max_frame_size, deadline) do
          {:ok, response}
        else
          {:ok, %{tag: _other_tag}} ->
            {:error, Error.new(:invalid_frame, :unexpected_mux_tag)}

          {:error, err} ->
            {:error, err}
        end
      after
        :ok = cfg.transport.close(sock)
      end
    end
  end

  defp run_connect_handshake(cfg, sock, device_id, port, deadline) do
    {machine, actions} = Connect.start(Connect.new(), :caller, device_id, port, @request_tag)

    with :ok <- execute_connect_actions(actions, cfg.transport, sock),
         {:ok, frame} <- recv_mux_frame(cfg.transport, sock, cfg.max_frame_size, deadline) do
      {_next_machine, reply_actions} = Connect.step(machine, {:frame, frame})
      extract_connect_reply(reply_actions)
    end
  end

  defp execute_connect_actions([], _transport, _sock), do: :ok

  defp execute_connect_actions([{:send, tag, payload} | rest], transport, sock) do
    with {:ok, encoded} <- MuxFrame.encode_plist(tag, payload),
         :ok <- send_raw(transport, sock, encoded) do
      execute_connect_actions(rest, transport, sock)
    end
  end

  defp execute_connect_actions([{:reply, :caller, {:error, err}} | _rest], _transport, _sock) do
    {:error, err}
  end

  defp extract_connect_reply([{:reply, :caller, :ok} | _rest]), do: :ok
  defp extract_connect_reply([{:reply, :caller, {:error, err}} | _rest]), do: {:error, err}
  defp extract_connect_reply([_other | rest]), do: extract_connect_reply(rest)

  defp extract_connect_reply([]),
    do: {:error, Error.new(:invalid_frame, :unexpected_connect_response)}

  # Exact-length header + payload read so we never over-read bytes belonging
  # to a tunneled device service after `Connect` succeeds.
  defp recv_mux_frame(transport, sock, max_frame_size, deadline) do
    header_size = MuxFrame.header_size()

    with {:ok,
          <<size::unsigned-little-32, version::unsigned-little-32, message::unsigned-little-32,
            tag::unsigned-little-32>>} <-
           recv_raw(transport, sock, header_size, remaining_timeout(deadline)),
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
    recv_raw(transport, sock, payload_size, remaining_timeout(deadline))
  end

  # ---------------------------------------------------------------------------
  # Response parsers
  # ---------------------------------------------------------------------------

  defp parse_device_list(%{"DeviceList" => list}) when is_list(list) do
    parse_device_entries(list, [])
  end

  defp parse_device_list(%{"MessageType" => "Result", "Number" => code})
       when is_integer(code) do
    {:error, Error.new(:usbmux_error, MuxFrame.result_reason(code))}
  end

  defp parse_device_list(_other) do
    {:error, Error.new(:invalid_frame, :unexpected_device_list)}
  end

  defp parse_device_entries([], acc), do: {:ok, Enum.reverse(acc)}

  defp parse_device_entries([%{"DeviceID" => id, "Properties" => props} | rest], acc)
       when is_integer(id) and id >= 0 and is_map(props) do
    parse_device_entries(rest, [Device.from_properties(id, props) | acc])
  end

  defp parse_device_entries(_invalid, _acc) do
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

  defp parse_opts(opts) do
    if Keyword.keyword?(opts) do
      endpoint = Keyword.get(opts, :endpoint, Socket.default_endpoint())
      transport = Keyword.get(opts, :transport, Socket)
      timeout = Keyword.get(opts, :timeout, @default_timeout)
      max_frame_size = Keyword.get(opts, :max_frame_size, @default_max_frame_size)

      cond do
        not is_atom(transport) or transport == nil ->
          {:error, Error.new(:invalid_option, {:transport, transport})}

        not is_integer(max_frame_size) or max_frame_size < MuxFrame.header_size() ->
          {:error, Error.new(:invalid_option, {:max_frame_size, max_frame_size})}

        true ->
          with {:ok, valid_timeout} <- validate_timeout(timeout) do
            {:ok,
             %{
               endpoint: endpoint,
               transport: transport,
               timeout: valid_timeout,
               max_frame_size: max_frame_size
             }}
          end
      end
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp open_socket(Socket, endpoint, timeout) do
    Socket.connect(endpoint, timeout: timeout)
  end

  defp open_socket(transport, endpoint, _timeout) do
    case transport.connect(endpoint) do
      {:ok, sock} -> {:ok, sock}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  defp send_raw(transport, sock, payload) do
    case transport.send(sock, payload) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  defp recv_raw(transport, sock, length, timeout) do
    case transport.recv(sock, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  defp base_request(type) do
    %{
      "MessageType" => type,
      "ProgName" => "cordial",
      "ClientVersionString" => "cordial"
    }
  end

  defp normalize_error(:closed), do: Error.new(:closed)
  defp normalize_error(:timeout), do: Error.new(:timeout)
  defp normalize_error(%Error{} = err), do: err
  defp normalize_error(reason), do: Error.new(:transport_error, reason)
end
