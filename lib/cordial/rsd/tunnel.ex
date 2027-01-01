defmodule Cordial.RSD.Tunnel do
  @moduledoc false

  # Internal Layer 3 consumer-owned CoreDeviceProxy tunnel worker.
  #
  # Setup runs in the calling process (opening CoreDeviceProxy through
  # `Cordial.open_service/3` and completing the exact-length `CDTunnel`
  # handshake under a single deadline), then hands the passive proxy channel off
  # to an unlinked `:temporary` worker under `Cordial.RSD.Supervisor` using the
  # Syslog handoff pattern:
  #
  #   1. Zero device I/O in `init/1`.
  #   2. Monitor the opener through activation, then monitor the consumer for
  #      the full tunnel lifetime.
  #   3. Run `SmolNet` with `link_down: :stop`, bounded `:egress_credit`, and
  #      protected egress/routes/addresses/MTU options.
  #   4. Pump inbound IPv6 packets via a private linked feeder process while the
  #      proxy channel remains passive (`active: :once` re-armed only after the
  #      batch completes), so `SmolNet.ingress/2` waiting on egress credit can
  #      never block this worker from forwarding egress and returning credit.

  use GenServer, restart: :temporary

  @compile {:no_warn_undefined, [SmolNet]}

  require Logger

  alias Cordial.{Channel, Deadline, Device, Error, Lockdown, Options, Session, Usbmux, Worker}
  alias Cordial.Transport.SmolNet, as: SmolNetTransport
  alias Cordial.Wire.{CDTunnel, IPv6Frame}

  @service_name "com.apple.internal.devicecompute.CoreDeviceProxy"
  @default_timeout 10_000
  @default_connect_timeout 5_000
  @cleanup_timeout 1_000
  @egress_packet_credit 64
  @min_egress_byte_credit 256 * 1024

  # CoreDeviceProxy intermittently loses data from larger writes, which stalls
  # TCP inside the tunnel (observed on iOS 27.2 over USB). Packets may span
  # writes: the device reassembles them.
  @max_proxy_write_size 8_192

  @hibernate_after 15_000

  # Non-fatal per-packet ingress rejections from SmolNet: drop the bad packet
  # instead of tearing down an otherwise healthy tunnel.
  @dropped_ingress_reasons [:invalid_packet, :packet_too_large, :unsupported_family]

  @type t :: %__MODULE__{
          pid: pid(),
          server_address: :inet.ip6_address(),
          rsd_port: 1..65_535,
          client_address: :inet.ip6_address(),
          prefix_length: 0..128,
          mtu: pos_integer(),
          transport: module(),
          stack: term()
        }

  @enforce_keys [
    :pid,
    :server_address,
    :rsd_port,
    :client_address,
    :prefix_length,
    :mtu,
    :transport,
    :stack
  ]
  defstruct [
    :pid,
    :server_address,
    :rsd_port,
    :client_address,
    :prefix_length,
    :mtu,
    :transport,
    :stack
  ]

  defmodule State do
    @moduledoc false

    defstruct [
      :channel,
      :stack,
      :stack_mon,
      :link_ref,
      :ingress_pid,
      :ingress_ref,
      :consumer,
      :consumer_mon,
      :opener,
      :opener_mon,
      ipv6_buffer: <<>>,
      ipv6_max_frame_size: 65_575,
      rsd_directory: nil,
      refresh_holder: nil,
      refresh_waiters: []
    ]
  end

  @doc false
  @spec service_name() :: String.t()
  def service_name, do: @service_name

  @doc false
  @spec open(Cordial.target(), keyword()) :: {:ok, t()} | {:error, Error.t()}
  def open(target, opts \\ []) do
    case classify_and_validate!(target, opts) do
      {:error, _} = err ->
        err

      {:ok, kind, validated_opts} ->
        cfg = extract_config(kind, validated_opts)

        with :ok <- ensure_smolnet_available() do
          open_and_attach(target, cfg)
        end
    end
  end

  @doc false
  @spec connect(t(), 1..65_535, timeout()) :: {:ok, Channel.t()} | {:error, Error.t()}
  def connect(
        %__MODULE__{pid: pid, server_address: addr, transport: transport, stack: stack},
        port,
        timeout \\ @default_connect_timeout
      )
      when is_integer(port) and port in 1..65_535 do
    timeout = Options.timeout!(timeout)

    if Process.alive?(pid) do
      case transport.connect({:smolnet, stack, addr, port}, timeout) do
        {:ok, sock} -> {:ok, Channel.new(transport, sock, false)}
        {:error, reason} -> {:error, connect_error(pid, reason)}
      end
    else
      {:error, Error.new(:closed)}
    end
  end

  defp connect_error(pid, reason) do
    if Process.alive?(pid), do: Error.from_reason(reason), else: Error.new(:closed)
  end

  @doc false
  @spec controlling_process(t() | pid(), pid(), timeout()) :: :ok | {:error, Error.t()}
  def controlling_process(tunnel_or_pid, new_consumer, timeout \\ @default_connect_timeout)

  def controlling_process(%__MODULE__{pid: pid}, new_consumer, timeout) do
    controlling_process(pid, new_consumer, timeout)
  end

  def controlling_process(pid, new_consumer, timeout)
      when is_pid(pid) and is_pid(new_consumer) and node(new_consumer) == node() do
    valid_timeout = Options.timeout!(timeout)

    Worker.call(fn ->
      GenServer.call(pid, {:controlling_process, new_consumer}, valid_timeout)
    end)
  end

  @doc false
  @spec alive?(t() | pid()) :: boolean()
  def alive?(%__MODULE__{pid: pid}), do: Process.alive?(pid)
  def alive?(pid) when is_pid(pid), do: Process.alive?(pid)

  @doc false
  @spec stop(t() | pid(), timeout()) :: :ok
  def stop(tunnel_or_pid, timeout \\ @default_connect_timeout)

  def stop(%__MODULE__{pid: pid}, timeout), do: stop(pid, timeout)

  def stop(pid, timeout) when is_pid(pid) do
    valid_timeout = Options.timeout!(timeout)
    Worker.stop(pid, fn -> GenServer.stop(pid, :normal, valid_timeout) end)
  end

  @doc false
  @spec stop_or_kill(t() | pid(), timeout()) :: :ok
  def stop_or_kill(tunnel_or_pid, timeout \\ @cleanup_timeout)

  def stop_or_kill(%__MODULE__{pid: pid}, timeout), do: stop_or_kill(pid, timeout)

  def stop_or_kill(pid, timeout) when is_pid(pid) do
    case Options.timeout!(timeout) do
      0 ->
        Worker.kill(pid)

      valid_timeout ->
        Worker.stop_or_kill(pid, fn -> GenServer.stop(pid, :normal, valid_timeout) end)
    end
  end

  @doc false
  @spec set_directory(t(), map(), %{String.t() => term()}, timeout()) :: :ok | {:error, Error.t()}
  def set_directory(
        %__MODULE__{pid: pid},
        peer_info,
        services,
        timeout \\ @default_connect_timeout
      )
      when is_map(peer_info) and is_map(services) do
    valid_timeout = Options.timeout!(timeout)

    Worker.call(fn ->
      GenServer.call(pid, {:set_directory, peer_info, services}, valid_timeout)
    end)
  end

  @doc false
  @spec get_directory(t(), timeout()) ::
          {:ok, %{info: map(), services: %{String.t() => term()}}} | {:error, Error.t()}
  def get_directory(%__MODULE__{pid: pid}, timeout \\ @default_connect_timeout) do
    valid_timeout = Options.timeout!(timeout)
    Worker.call(fn -> GenServer.call(pid, :get_directory, valid_timeout) end)
  end

  @doc false
  @spec lookup_service(t(), String.t(), timeout()) :: {:ok, term()} | {:error, Error.t()}
  def lookup_service(%__MODULE__{pid: pid}, service_name, timeout \\ @default_connect_timeout)
      when is_binary(service_name) do
    valid_timeout = Options.timeout!(timeout)
    Worker.call(fn -> GenServer.call(pid, {:lookup_service, service_name}, valid_timeout) end)
  end

  @doc false
  @spec acquire_refresh(t(), reference(), timeout()) :: :ok | {:error, Error.t()}
  def acquire_refresh(%__MODULE__{pid: pid}, lease_ref, timeout) when is_reference(lease_ref) do
    valid_timeout = Options.timeout!(timeout)

    case Worker.call(fn ->
           GenServer.call(pid, {:acquire_refresh, lease_ref}, valid_timeout)
         end) do
      :ok ->
        :ok

      {:error, %Error{reason: :timeout}} = err ->
        GenServer.cast(pid, {:release_refresh, lease_ref})
        err

      {:error, _} = err ->
        err
    end
  end

  @doc false
  @spec commit_refresh(t(), reference(), map(), %{String.t() => term()}, timeout()) ::
          :ok | {:error, Error.t()}
  def commit_refresh(
        %__MODULE__{pid: pid},
        lease_ref,
        peer_info,
        services,
        timeout \\ @default_connect_timeout
      )
      when is_reference(lease_ref) and is_map(peer_info) and is_map(services) do
    valid_timeout = Options.timeout!(timeout)

    Worker.call(fn ->
      GenServer.call(pid, {:commit_refresh, lease_ref, peer_info, services}, valid_timeout)
    end)
  end

  @doc false
  @spec release_refresh(t(), reference()) :: :ok
  def release_refresh(%__MODULE__{pid: pid}, lease_ref) when is_reference(lease_ref) do
    GenServer.cast(pid, {:release_refresh, lease_ref})
  end

  @doc false
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    GenServer.start_link(__MODULE__, opts, hibernate_after: @hibernate_after)
  end

  # ---------------------------------------------------------------------------
  # Caller-side setup & handoff
  # ---------------------------------------------------------------------------

  defp classify_and_validate!(%Device{id: id} = device, opts)
       when is_integer(id) and id >= 0 do
    validated =
      opts
      |> Options.validate!(:rsd_tunnel_ephemeral)
      |> then(&Usbmux.bind_route!(device, &1))
      |> Options.validate_endpoint!()

    {:ok, :ephemeral, validated}
  end

  defp classify_and_validate!(udid, opts) when is_binary(udid) do
    validated =
      opts
      |> Options.validate!(:rsd_tunnel_ephemeral)
      |> Options.validate_endpoint!()

    {:ok, :ephemeral, validated}
  end

  defp classify_and_validate!(target, opts) do
    case Session.fetch(target) do
      {:ok, %{link: link}} ->
        validated = Options.validate!(opts, :rsd_tunnel_service)
        Usbmux.validate_route!(link, validated)
        {:ok, :service, validated}

      :error ->
        case Lockdown.Conn.fetch(target) do
          {:ok, link} ->
            validated = Options.validate!(opts, :rsd_tunnel_service)
            Usbmux.validate_route!(link, validated)
            {:error, Error.new(:not_authenticated)}

          :error ->
            raise ArgumentError, "invalid target"
        end
    end
  end

  defp extract_config(kind, opts) do
    service_schema = if kind == :ephemeral, do: :ephemeral, else: :service

    %{
      timeout: Keyword.get(opts, :timeout, @default_timeout),
      mtu: Keyword.get(opts, :mtu, CDTunnel.default_mtu()),
      consumer: Keyword.get(opts, :consumer, self()),
      stack_opts: Keyword.get(opts, :stack_opts, []),
      service_opts: Options.take(opts, service_schema)
    }
  end

  defp ensure_smolnet_available do
    cond do
      not SmolNetTransport.available?() ->
        {:error, Error.new(:tunnel_error, :smolnet_unavailable)}

      Process.whereis(SmolNet.Supervisor) == nil ->
        {:error, Error.new(:tunnel_error, :smolnet_not_started)}

      true ->
        :ok
    end
  end

  defp open_and_attach(target, cfg) do
    deadline = Deadline.new(cfg.timeout)

    service_opts = Keyword.put(cfg.service_opts, :timeout, Deadline.remaining(deadline))

    with {:ok, %Channel{} = channel} <- Cordial.open_service(target, @service_name, service_opts) do
      Channel.close_on_error(channel, fn ->
        handshake_and_attach(channel, cfg, deadline)
      end)
    end
  end

  defp handshake_and_attach(channel, cfg, deadline) do
    with {:ok, params} <- run_cd_tunnel_handshake(channel, cfg.mtu, cfg.timeout, deadline) do
      attach_to_worker(channel, params, cfg, deadline)
    end
  end

  defp run_cd_tunnel_handshake(channel, mtu, initial_timeout, deadline) do
    with {:ok, request_frame} <- CDTunnel.encode_handshake_request(mtu),
         {:ok, send_timeout} <- handshake_send_timeout(initial_timeout, deadline),
         :ok <- Channel.send(channel, request_frame, send_timeout),
         {:ok, header_bin} <-
           Channel.recv(channel, CDTunnel.header_size(), Deadline.remaining(deadline)),
         {:ok, %{payload_length: len} = header} <- CDTunnel.decode_header(header_bin),
         {:ok, body_bin} <- recv_exact(channel, len, deadline) do
      CDTunnel.decode_handshake_body(header, body_bin, mtu)
    end
  end

  defp handshake_send_timeout(0, _deadline), do: {:ok, 0}

  defp handshake_send_timeout(_initial_timeout, deadline) do
    case Deadline.remaining(deadline) do
      0 -> {:error, Error.new(:timeout)}
      remaining -> {:ok, remaining}
    end
  end

  defp recv_exact(_channel, 0, _deadline), do: {:ok, <<>>}

  defp recv_exact(channel, len, deadline) when len > 0 do
    Channel.recv(channel, len, Deadline.remaining(deadline))
  end

  defp attach_to_worker(channel, params, cfg, deadline) do
    worker_opts = [
      consumer: cfg.consumer,
      opener: self()
    ]

    with {:ok, pid} <- start_worker_within_deadline(worker_opts, deadline) do
      case transfer_and_attach(channel, pid, params, cfg.stack_opts, deadline) do
        {:ok, %__MODULE__{} = tunnel} ->
          {:ok, tunnel}

        {:error, %Error{reason: :timeout} = err} ->
          :ok = Worker.kill(pid)
          :ok = Channel.close(channel, Deadline.remaining(deadline))
          {:error, err}

        {:error, err} ->
          :ok = Channel.close(channel, Deadline.remaining(deadline))
          :ok = stop_or_kill_worker(pid)
          {:error, err}
      end
    end
  end

  defp start_worker_within_deadline(worker_opts, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:error, Error.new(:timeout)}

      _remaining ->
        Worker.start_child(Cordial.RSD.Supervisor, {__MODULE__, worker_opts})
    end
  end

  defp transfer_and_attach(channel, pid, params, stack_opts, deadline) do
    with :ok <- transfer_channel(channel, pid) do
      Worker.call(fn ->
        GenServer.call(
          pid,
          {:attach, channel, params, stack_opts},
          Deadline.remaining(deadline)
        )
      end)
    end
  end

  defp transfer_channel(channel, pid) do
    case Channel.controlling_process(channel, pid) do
      :ok ->
        :ok

      {:error, err} ->
        if Process.alive?(pid), do: {:error, err}, else: {:error, Error.new(:closed)}
    end
  end

  defp stop_or_kill_worker(pid) do
    Worker.stop_or_kill(pid, fn -> GenServer.stop(pid, :normal, @cleanup_timeout) end)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks (zero I/O in init/1)
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    consumer = Keyword.get(opts, :consumer)
    opener = Keyword.get(opts, :opener)

    cond do
      not is_pid(consumer) or node(consumer) != node() ->
        {:stop, Error.new(:invalid_option, {:consumer, consumer})}

      opener != nil and (not is_pid(opener) or node(opener) != node()) ->
        {:stop, Error.new(:invalid_option, {:opener, opener})}

      true ->
        Process.flag(:trap_exit, true)
        consumer_mon = Process.monitor(consumer)

        {monitored_opener, opener_mon} =
          if opener != nil and opener != consumer do
            {opener, Process.monitor(opener)}
          else
            {nil, nil}
          end

        {:ok,
         %State{
           consumer: consumer,
           consumer_mon: consumer_mon,
           opener: monitored_opener,
           opener_mon: opener_mon
         }}
    end
  end

  @impl GenServer
  def handle_call(
        {:attach, %Channel{} = channel, params, extra_stack_opts},
        _from,
        %State{channel: nil, stack: nil} = state
      ) do
    start_tunnel_stack(state, channel, params, extra_stack_opts)
  end

  def handle_call({:attach, _channel, _params, _extra}, _from, state) do
    {:reply, {:error, Error.new(:invalid_state, :already_attached)}, state}
  end

  def handle_call(
        {:controlling_process, new_consumer},
        {from_pid, _tag},
        %State{consumer: consumer} = state
      )
      when from_pid == consumer do
    if Process.alive?(new_consumer) do
      if state.consumer_mon != nil, do: Process.demonitor(state.consumer_mon, [:flush])
      mon = Process.monitor(new_consumer)
      {:reply, :ok, %{state | consumer: new_consumer, consumer_mon: mon}}
    else
      {:stop, :normal, {:error, Error.new(:closed)}, state}
    end
  end

  def handle_call({:controlling_process, _new_consumer}, _from, state) do
    {:reply, {:error, Error.new(:invalid_state, :not_owner)}, state}
  end

  def handle_call({:set_directory, peer_info, services}, _from, state) do
    {:reply, :ok, %{state | rsd_directory: %{info: peer_info, services: services}}}
  end

  def handle_call(
        :get_directory,
        _from,
        %State{rsd_directory: %{info: _, services: _} = dir} = state
      ) do
    {:reply, {:ok, dir}, state}
  end

  def handle_call(:get_directory, _from, %State{rsd_directory: nil} = state) do
    {:reply, {:error, Error.new(:invalid_state, :uninitialized)}, state}
  end

  def handle_call(
        {:lookup_service, service_name},
        _from,
        %State{rsd_directory: %{services: services}} = state
      ) do
    case Map.fetch(services, service_name) do
      {:ok, service} -> {:reply, {:ok, service}, state}
      :error -> {:reply, {:error, Error.new(:service_not_found, service_name)}, state}
    end
  end

  def handle_call({:lookup_service, _service_name}, _from, %State{rsd_directory: nil} = state) do
    {:reply, {:error, Error.new(:invalid_state, :uninitialized)}, state}
  end

  def handle_call(
        {:acquire_refresh, lease_ref},
        {caller_pid, _tag},
        %State{refresh_holder: nil} = state
      ) do
    mon = Process.monitor(caller_pid)
    {:reply, :ok, %{state | refresh_holder: {caller_pid, lease_ref, mon}}}
  end

  def handle_call({:acquire_refresh, lease_ref}, {caller_pid, _tag} = from, state) do
    mon = Process.monitor(caller_pid)
    waiter = {from, caller_pid, lease_ref, mon}
    {:noreply, %{state | refresh_waiters: state.refresh_waiters ++ [waiter]}}
  end

  def handle_call(
        {:commit_refresh, lease_ref, peer_info, services},
        _from,
        %State{refresh_holder: {_pid, lease_ref, mon}} = state
      ) do
    Process.demonitor(mon, [:flush])

    next_state =
      %{state | rsd_directory: %{info: peer_info, services: services}, refresh_holder: nil}
      |> promote_next_waiter()

    {:reply, :ok, next_state}
  end

  def handle_call({:commit_refresh, _lease_ref, _peer_info, _services}, _from, state) do
    {:reply, {:error, Error.new(:invalid_state, :refresh_not_held)}, state}
  end

  @impl GenServer
  def handle_cast(
        {:release_refresh, lease_ref},
        %State{refresh_holder: {_pid, lease_ref, mon}} = state
      ) do
    Process.demonitor(mon, [:flush])
    {:noreply, promote_next_waiter(%{state | refresh_holder: nil})}
  end

  def handle_cast({:release_refresh, lease_ref}, state) do
    {:noreply, drop_waiter_by_lease(state, lease_ref)}
  end

  @impl GenServer
  def handle_info(
        {:DOWN, ref, :process, pid, _reason},
        %State{consumer: pid, consumer_mon: ref} = state
      )
      when ref != nil do
    {:stop, :normal, %{state | consumer: nil, consumer_mon: nil}}
  end

  def handle_info(
        {:DOWN, ref, :process, pid, _reason},
        %State{channel: nil, opener: pid, opener_mon: ref} = state
      )
      when ref != nil do
    {:stop, :normal, %{state | opener: nil, opener_mon: nil}}
  end

  def handle_info(
        {:DOWN, ref, :process, _obj, _reason},
        %State{stack_mon: ref} = state
      )
      when ref != nil do
    {:stop, :normal, %{state | stack: nil, stack_mon: nil}}
  end

  def handle_info(
        {:DOWN, ref, :process, pid, _reason},
        %State{refresh_holder: {pid, _lease_ref, ref}} = state
      ) do
    {:noreply, promote_next_waiter(%{state | refresh_holder: nil})}
  end

  def handle_info({:DOWN, ref, :process, _pid, _reason}, state) do
    {:noreply, drop_waiter_by_mon(state, ref)}
  end

  def handle_info(
        {:smol_stack, link_ref, :egress, packets},
        %State{link_ref: link_ref, channel: %Channel{} = channel, stack: stack} = state
      ) do
    {packet_count, payload} = coalesce_egress(packets)

    case send_to_proxy(channel, payload) do
      :ok ->
        case SmolNet.grant_egress(stack, packet_count, byte_size(payload)) do
          :ok -> {:noreply, state}
          {:error, _reason} -> {:stop, :normal, state}
        end

      {:error, _err} ->
        {:stop, :normal, state}
    end
  end

  def handle_info(
        {:smol_stack, link_ref, :link_down, _reason},
        %State{link_ref: link_ref} = state
      ) do
    {:stop, :normal, state}
  end

  def handle_info(
        {:ingress_done, ref, :ok},
        %State{ingress_ref: ref, channel: %Channel{} = channel} = state
      )
      when ref != nil do
    case Channel.setopts(channel, active: :once) do
      :ok -> {:noreply, %{state | ingress_ref: nil}}
      {:error, _err} -> {:stop, :normal, %{state | ingress_ref: nil}}
    end
  end

  def handle_info(
        {:ingress_done, ref, {:error, _err}},
        %State{ingress_ref: ref} = state
      )
      when ref != nil do
    {:stop, :normal, %{state | ingress_ref: nil}}
  end

  def handle_info({:EXIT, pid, _reason}, %State{ingress_pid: pid} = state)
      when is_pid(pid) do
    {:stop, :normal, %{state | ingress_pid: nil}}
  end

  def handle_info(_msg, %State{channel: nil} = state) do
    {:noreply, state}
  end

  def handle_info(msg, %State{channel: %Channel{} = channel} = state) do
    case Channel.handle_msg(channel, msg) do
      {:data, chunk} ->
        handle_inbound_chunk(state, chunk)

      :closed ->
        {:stop, :normal, state}

      {:error, _err} ->
        {:stop, :normal, state}

      :ignore ->
        {:noreply, state}
    end
  end

  @impl GenServer
  def terminate(_reason, %State{} = state) do
    if state.consumer_mon != nil, do: Process.demonitor(state.consumer_mon, [:flush])
    if state.opener_mon != nil, do: Process.demonitor(state.opener_mon, [:flush])
    if state.stack_mon != nil, do: Process.demonitor(state.stack_mon, [:flush])
    cleanup_refresh_state(state)
    stop_ingress_feeder(state.ingress_pid)
    safe_stop_stack(state.stack)
    if state.channel != nil, do: :ok = Channel.close(state.channel)
    :ok
  end

  # ---------------------------------------------------------------------------
  # Stack bring-up & packet pump
  # ---------------------------------------------------------------------------

  defp start_tunnel_stack(%State{} = state, channel, params, extra_stack_opts) do
    link_ref = make_ref()
    stack_opts = build_protected_stack_opts(params, link_ref, extra_stack_opts)

    case start_smolnet_stack(stack_opts) do
      {:ok, stack} ->
        stack_mon = SmolNet.monitor(stack)
        worker = self()
        ingress_pid = spawn_link(fn -> ingress_feeder_loop(worker, stack) end)

        active_state = %State{
          state
          | channel: channel,
            stack: stack,
            stack_mon: stack_mon,
            link_ref: link_ref,
            ingress_pid: ingress_pid,
            ipv6_buffer: <<>>,
            ipv6_max_frame_size: max(params.mtu, IPv6Frame.default_max_frame_size())
        }

        finalize_activation(active_state, params)

      {:error, err} ->
        :ok = Channel.close(channel, 0)
        {:stop, :normal, {:error, err}, state}
    end
  end

  defp finalize_activation(active_state, params) do
    with :ok <- Channel.setopts(active_state.channel, active: :once),
         {:ok, released_state} <- release_opener(active_state),
         :ok <- verify_consumer_alive(released_state) do
      tunnel = %__MODULE__{
        pid: self(),
        server_address: params.server_address,
        rsd_port: params.server_rsd_port,
        client_address: params.client_address,
        prefix_length: params.prefix_length,
        mtu: params.mtu,
        transport: SmolNetTransport,
        stack: released_state.stack
      }

      {:reply, {:ok, tunnel}, released_state}
    else
      {:opener_down, cleared_state} ->
        {:stop, :normal, {:error, Error.new(:closed)}, cleared_state}

      :consumer_down ->
        {:stop, :normal, {:error, Error.new(:closed)}, active_state}

      {:error, err} ->
        {:stop, :normal, {:error, err}, active_state}
    end
  end

  defp build_protected_stack_opts(params, link_ref, extra_stack_opts) do
    default_bytes = max(@min_egress_byte_credit, @egress_packet_credit * params.mtu)
    default_credit = {@egress_packet_credit, default_bytes}
    {egress_credit, safe_extras} = Keyword.pop(extra_stack_opts, :egress_credit, default_credit)

    # Protected options are always applied last and cannot be overridden.
    safe_extras
    |> Keyword.take([:limits, :test_tcp_timers])
    |> Keyword.put(:egress, {self(), link_ref})
    |> Keyword.put(:addresses, [{params.client_address, params.prefix_length}])
    |> Keyword.put(:routes, [{{0, 0, 0, 0, 0, 0, 0, 0}, 0, params.server_address}])
    |> Keyword.put(:mtu, params.mtu)
    |> Keyword.put(:egress_credit, egress_credit)
    |> Keyword.put(:link_down, :stop)
  end

  defp start_smolnet_stack(stack_opts) do
    case SmolNet.start_stack(stack_opts) do
      {:ok, stack} -> {:ok, stack}
      {:error, reason} -> {:error, Error.new(:tunnel_error, {:smolnet_start_failed, reason})}
    end
  catch
    :exit, {:noproc, _} ->
      {:error, Error.new(:tunnel_error, :smolnet_not_started)}

    :exit, reason ->
      {:error, Error.new(:tunnel_error, {:smolnet_start_failed, reason})}
  end

  defp safe_stop_stack(nil), do: :ok

  defp safe_stop_stack(stack) do
    _ = SmolNet.stop_stack(stack)
    :ok
  catch
    :exit, _reason -> :ok
  end

  defp release_opener(%State{opener_mon: nil} = state), do: {:ok, state}

  defp release_opener(%State{opener_mon: mon_ref} = state) do
    cleared = %{state | opener: nil, opener_mon: nil}

    if Process.demonitor(mon_ref, [:flush, :info]) do
      {:ok, cleared}
    else
      {:opener_down, cleared}
    end
  end

  defp verify_consumer_alive(%State{consumer: consumer}) when is_pid(consumer) do
    if Process.alive?(consumer), do: :ok, else: :consumer_down
  end

  defp handle_inbound_chunk(state, chunk) do
    case IPv6Frame.feed(state.ipv6_buffer, chunk, state.ipv6_max_frame_size) do
      {:ok, [], rest} ->
        next_buf = maybe_copy(rest)

        case Channel.setopts(state.channel, active: :once) do
          :ok -> {:noreply, %{state | ipv6_buffer: next_buf}}
          {:error, _err} -> {:stop, :normal, %{state | ipv6_buffer: next_buf}}
        end

      {:ok, packets, rest} ->
        ref = make_ref()
        send(state.ingress_pid, {:feed, ref, packets})
        {:noreply, %{state | ipv6_buffer: maybe_copy(rest), ingress_ref: ref}}

      {:error, _prefix_packets, _err} ->
        {:stop, :normal, state}
    end
  end

  defp ingress_feeder_loop(worker, stack) do
    receive do
      {:feed, ref, packets} ->
        result = feed_packets_to_stack(stack, packets)
        send(worker, {:ingress_done, ref, result})
        ingress_feeder_loop(worker, stack)
    end
  end

  defp feed_packets_to_stack(_stack, []), do: :ok

  defp feed_packets_to_stack(stack, [packet | rest]) do
    case SmolNet.ingress(stack, packet) do
      :ok ->
        feed_packets_to_stack(stack, rest)

      {:error, reason} when reason in @dropped_ingress_reasons ->
        Logger.debug(fn ->
          "CoreDeviceProxy tunnel dropped #{byte_size(packet)}-byte IPv6 packet: #{inspect(reason)}"
        end)

        feed_packets_to_stack(stack, rest)

      {:error, reason} ->
        {:error, Error.new(:tunnel_error, {:smolnet_ingress_failed, reason})}
    end
  end

  defp stop_ingress_feeder(nil), do: :ok

  defp stop_ingress_feeder(pid) when is_pid(pid) do
    Process.unlink(pid)
    Worker.kill(pid)
  end

  defp coalesce_egress(packets) when is_list(packets) do
    {length(packets), IO.iodata_to_binary(packets)}
  end

  defp coalesce_egress(packet) when is_binary(packet) do
    {1, packet}
  end

  defp send_to_proxy(channel, <<chunk::binary-size(@max_proxy_write_size), rest::binary>>)
       when rest != <<>> do
    with :ok <- Channel.send(channel, chunk), do: send_to_proxy(channel, rest)
  end

  defp send_to_proxy(channel, payload), do: Channel.send(channel, payload)

  # Avoid pinning a large refc read buffer with a tiny leftover sub-binary.
  defp maybe_copy(bin) do
    if byte_size(bin) * 2 < :binary.referenced_byte_size(bin), do: :binary.copy(bin), else: bin
  end

  defp promote_next_waiter(%State{refresh_waiters: []} = state), do: state

  defp promote_next_waiter(%State{refresh_waiters: [{from, pid, lease_ref, mon} | rest]} = state) do
    if Process.alive?(pid) do
      GenServer.reply(from, :ok)
      %{state | refresh_holder: {pid, lease_ref, mon}, refresh_waiters: rest}
    else
      Process.demonitor(mon, [:flush])
      promote_next_waiter(%{state | refresh_waiters: rest})
    end
  end

  defp drop_waiter_by_lease(%State{refresh_waiters: waiters} = state, lease_ref) do
    {dropped, kept} =
      Enum.split_with(waiters, fn {_from, _pid, ref, _mon} -> ref == lease_ref end)

    Enum.each(dropped, fn {_from, _pid, _ref, mon} -> Process.demonitor(mon, [:flush]) end)
    %{state | refresh_waiters: kept}
  end

  defp drop_waiter_by_mon(%State{refresh_waiters: waiters} = state, mon_ref) do
    kept = Enum.reject(waiters, fn {_from, _pid, _ref, mon} -> mon == mon_ref end)
    %{state | refresh_waiters: kept}
  end

  defp cleanup_refresh_state(%State{refresh_holder: holder, refresh_waiters: waiters}) do
    case holder do
      {_pid, _lease, mon} -> Process.demonitor(mon, [:flush])
      nil -> :ok
    end

    Enum.each(waiters, fn {from, _pid, _lease, mon} ->
      Process.demonitor(mon, [:flush])
      GenServer.reply(from, {:error, Error.new(:closed)})
    end)

    :ok
  end
end
