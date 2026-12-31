defmodule Cordial.MonitorLawDirectTransport do
  @moduledoc false
  @behaviour Cordial.Transport

  use Lynx.Recorder

  @impl Cordial.Transport
  def connect(:direct, _timeout), do: {:ok, :direct_sock}
  def connect(:manual, _timeout), do: {:ok, :manual_sock}
  def connect(:sync_ack, _timeout), do: {:ok, :sync_ack_sock}
  def connect(:sync_reject, _timeout), do: {:ok, :sync_reject_sock}
  def connect(other, _timeout), do: {:error, {:invalid_endpoint, other}}

  @impl Cordial.Transport
  def send(
        :direct_sock,
        {:tuple_frame, %{tag: 1, payload: %{"MessageType" => msg_type}}},
        _timeout
      ) do
    if msg_type == "Listen" do
      ack = {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}
      Kernel.send(self(), {:direct_transport, :direct_sock, {:data, ack}})
    end

    :ok
  end

  def send(:direct_sock, _frame, _timeout), do: :ok
  def send(:manual_sock, _frame, _timeout), do: :ok
  def send(:sync_ack_sock, _frame, _timeout), do: :ok
  def send(:sync_reject_sock, _frame, _timeout), do: :ok
  def send(_sock, _frame, _timeout), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def recv(:sync_ack_sock, 0, _timeout) do
    {:ok, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}}
  end

  def recv(:sync_reject_sock, 0, _timeout) do
    {:ok, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 1}}}}
  end

  def recv(_sock, _len, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def setopts(:direct_sock, _opts), do: :ok
  def setopts(:manual_sock, _opts), do: :ok
  def setopts(:sync_ack_sock, _opts), do: :ok
  def setopts(:sync_reject_sock, _opts), do: :ok
  def setopts(_sock, _opts), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def controlling_process(:direct_sock, _pid), do: :ok
  def controlling_process(:manual_sock, _pid), do: :ok
  def controlling_process(:sync_ack_sock, _pid), do: :ok
  def controlling_process(:sync_reject_sock, _pid), do: :ok
  def controlling_process(_sock, _pid), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def close(_sock), do: :ok

  @impl Cordial.Transport
  def handle_msg({:direct_transport, sock, {:data, frame}}, sock)
      when sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock,
      do: {:data, frame}

  def handle_msg({:direct_transport, sock, :closed}, sock)
      when sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock,
      do: :closed

  def handle_msg({:direct_transport, sock, {:error, reason}}, sock)
      when sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock,
      do: {:error, reason}

  def handle_msg(_msg, _sock), do: :ignore

  def push(monitor, frame), do: push(monitor, :direct_sock, frame)

  def push(monitor, sock, frame) do
    Kernel.send(monitor, {:direct_transport, sock, {:data, frame}})
    :ok
  end

  def drop(monitor), do: drop(monitor, :direct_sock)

  def drop(monitor, sock) do
    Kernel.send(monitor, {:direct_transport, sock, :closed})
    :ok
  end
end

defmodule Cordial.MonitorLawClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, opts) when is_list(opts) do
    %{
      monitor: monitor,
      tag: get_opt(opts, :tag, :sub),
      subscribed?: false,
      event_step: get_opt(opts, :event_step, :attach),
      allow_dup?: get_opt(opts, :allow_dup?, true),
      allow_drop?: get_opt(opts, :allow_drop?, false),
      allow_crash?: get_opt(opts, :allow_crash?, true)
    }
  end

  @impl Lynx.Client
  def turn(%{subscribed?: false} = state) do
    assert_no_post_unsubscribe_delivery(state.tag)

    choices do
      :subscribe ->
        case Monitor.subscribe(state.monitor, state.tag, :infinity) do
          {:ok, _devices} ->
            {:ok, %{state | subscribed?: true}}

          {:error, _err} ->
            {:ok, state}
        end

      :emit_event when state.event_step == :emit ->
        case Monitor.devices(state.monitor, :infinity) do
          {:ok, []} ->
            :ok = MonitorLawDirectTransport.push(state.monitor, @attach_dev1)
            {:ok, %{state | event_step: :done}}

          {:ok, _devices} ->
            :ok = MonitorLawDirectTransport.push(state.monitor, @detach_dev1)
            {:ok, %{state | event_step: :done}}

          {:error, _err} ->
            {:ok, %{state | event_step: :done}}
        end

      :drop when state.allow_drop? ->
        :ok = MonitorLawDirectTransport.drop(state.monitor)
        {:ok, %{state | allow_drop?: false, event_step: :done}}
    end
  end

  def turn(%{subscribed?: true} = state) do
    drain_subscribed(state.tag)

    choices do
      :unsubscribe ->
        :ok = Monitor.unsubscribe(state.monitor, state.tag, :infinity)
        # Erlang preserves point-to-point FIFO ordering from Monitor to this
        # subscriber, so any notification sent before handle_call(:unsubscribe)
        # is already queued ahead of the :ok reply. Draining here guarantees
        # any later {tag, _} message is a post-unsubscribe delivery bug.
        drain_subscribed(state.tag)
        {:ok, %{state | subscribed?: false}}

      :dup_subscribe when state.allow_dup? ->
        _res = Monitor.subscribe(state.monitor, state.tag, :infinity)
        {:ok, state}

      :crash when state.allow_crash? ->
        {:stop, :crashed, state}
    end
  end

  defp assert_no_post_unsubscribe_delivery(tag) do
    receive do
      {msg_tag, _unexpected} ->
        if msg_tag == tag do
          :erlang.error({:post_unsubscribe_delivery, tag})
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end
    after
      0 -> :ok
    end
  end

  defp drain_subscribed(tag) do
    receive do
      {msg_tag, {:attached, %Device{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:detached, %Device{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, :closed} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:error, %Error{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, unexpected} ->
        :erlang.error({:unexpected_notification, msg_tag, unexpected})
    after
      0 -> :ok
    end
  end

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end

defmodule Cordial.MonitorLawMultiTagClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, t1?: false, t2?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    choices do
      :sub_both when not state.t1? and not state.t2? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t1, :infinity)
        {:ok, _} = Monitor.subscribe(state.monitor, :t2, :infinity)
        {:ok, %{state | t1?: true, t2?: true}}

      :sub_t1 when not state.t1? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t1, :infinity)
        {:ok, %{state | t1?: true}}

      :sub_t2 when not state.t2? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t2, :infinity)
        {:ok, %{state | t2?: true}}

      :unsub_t1 when state.t1? ->
        :ok = Monitor.unsubscribe(state.monitor, :t1, :infinity)
        {:ok, %{state | t1?: false}}

      :crash ->
        {:stop, :crashed, state}
    end
  end
end

defmodule Cordial.MonitorLawReachClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, saw_attached?: false, saw_detached?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    {:ok, []} = Monitor.subscribe(state.monitor, :reach, :infinity)
    :ok = MonitorLawDirectTransport.push(state.monitor, @attach_dev1)
    :ok = MonitorLawDirectTransport.push(state.monitor, @detach_dev1)

    saw_attached? =
      receive do
        {:reach, {:attached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    saw_detached? =
      receive do
        {:reach, {:detached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    :ok = Monitor.unsubscribe(state.monitor, :reach, :infinity)

    {:stop, :normal, %{state | saw_attached?: saw_attached?, saw_detached?: saw_detached?}}
  end
end

defmodule Cordial.MonitorLawCloseReachClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.MonitorLawDirectTransport
  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, saw_closed?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    {:ok, []} = Monitor.subscribe(state.monitor, :close_reach, :infinity)
    :ok = MonitorLawDirectTransport.drop(state.monitor)

    saw_closed? =
      receive do
        {:close_reach, :closed} -> true
      end

    {:stop, :normal, %{state | saw_closed?: saw_closed?}}
  end
end

defmodule Cordial.MonitorLawPeer do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.MonitorLawDirectTransport

  @listen_ack {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}
  @listen_reject {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 1}}}

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, peer_phase: :starting}
  end

  @impl Lynx.Client
  def turn(%{peer_phase: :starting} = state) do
    choices do
      :ack ->
        :ok = MonitorLawDirectTransport.push(state.monitor, :manual_sock, @listen_ack)
        {:ok, %{state | peer_phase: :listening}}

      :reject ->
        :ok = MonitorLawDirectTransport.push(state.monitor, :manual_sock, @listen_reject)
        {:stop, :normal, %{state | peer_phase: :closed}}

      :drop ->
        :ok = MonitorLawDirectTransport.drop(state.monitor, :manual_sock)
        {:stop, :normal, %{state | peer_phase: :closed}}

      :delay ->
        {:stop, :normal, state}
    end
  end

  def turn(%{peer_phase: :listening} = state) do
    choices do
      :attach_detach ->
        :ok = MonitorLawDirectTransport.push(state.monitor, :manual_sock, @attach_dev1)
        :ok = MonitorLawDirectTransport.push(state.monitor, :manual_sock, @detach_dev1)
        {:stop, :normal, %{state | peer_phase: :done}}

      :attach ->
        :ok = MonitorLawDirectTransport.push(state.monitor, :manual_sock, @attach_dev1)
        {:stop, :normal, %{state | peer_phase: :done}}

      :drop ->
        :ok = MonitorLawDirectTransport.drop(state.monitor, :manual_sock)
        {:stop, :normal, %{state | peer_phase: :closed}}
    end
  end
end

defmodule Cordial.MonitorLawStartingClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error}
  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, tag) do
    %{monitor: monitor, tag: tag, subscribed?: false, terminal: nil}
  end

  @impl Lynx.Client
  def turn(%{subscribed?: false} = state) do
    assert_no_post_unsubscribe_delivery(state.tag)

    choices do
      :subscribe ->
        case Monitor.subscribe(state.monitor, state.tag, :infinity) do
          {:ok, _devices} ->
            {:ok, %{state | subscribed?: true, terminal: nil}}

          {:error, %Error{} = err} ->
            _reason = assert_expected_error(err)
            assert_no_post_unsubscribe_delivery(state.tag)
            {:ok, state}
        end

      :devices ->
        case Monitor.devices(state.monitor, :infinity) do
          {:ok, _devices} ->
            assert_no_post_unsubscribe_delivery(state.tag)
            {:ok, state}

          {:error, %Error{} = err} ->
            _reason = assert_expected_error(err)
            assert_no_post_unsubscribe_delivery(state.tag)
            {:ok, state}
        end
    end
  end

  def turn(%{subscribed?: true} = state) do
    seen_terminal = drain_subscribed(state.tag, state.terminal)

    choices do
      :devices ->
        case Monitor.devices(state.monitor, :infinity) do
          {:ok, _devices} ->
            assert_no_terminal(state.tag, seen_terminal)
            {:ok, %{state | terminal: nil}}

          {:error, %Error{} = err} ->
            reason = assert_expected_error(err)
            final_terminal = drain_subscribed(state.tag, seen_terminal)
            assert_exact_terminal(state.tag, final_terminal, reason)
            {:ok, %{state | terminal: final_terminal}}
        end

      :dup_subscribe ->
        case Monitor.subscribe(state.monitor, state.tag, :infinity) do
          {:ok, _devices} ->
            assert_no_terminal(state.tag, seen_terminal)
            {:ok, %{state | terminal: nil}}

          {:error, %Error{} = err} ->
            reason = assert_expected_error(err)
            final_terminal = drain_subscribed(state.tag, seen_terminal)
            assert_exact_terminal(state.tag, final_terminal, reason)
            {:ok, %{state | terminal: final_terminal}}
        end

      :unsubscribe ->
        :ok = Monitor.unsubscribe(state.monitor, state.tag, :infinity)
        final_terminal = drain_subscribed(state.tag, seen_terminal)
        {:ok, %{state | subscribed?: false, terminal: final_terminal}}

      :crash ->
        {:stop, :crashed, %{state | terminal: seen_terminal}}
    end
  end

  defp assert_expected_error(%Error{reason: :closed, detail: nil}), do: :closed

  defp assert_expected_error(%Error{reason: :usbmux_error, detail: :bad_command}),
    do: :usbmux_error

  defp assert_expected_error(other), do: :erlang.error({:unexpected_error, other})

  defp assert_no_terminal(_tag, nil), do: :ok

  defp assert_no_terminal(tag, seen_terminal) do
    :erlang.error({:alive_after_terminal_notification, tag, seen_terminal})
  end

  defp assert_exact_terminal(_tag, expected, expected), do: :ok

  defp assert_exact_terminal(tag, nil, expected) do
    :erlang.error({:missing_terminal_notification, tag, expected})
  end

  defp assert_exact_terminal(tag, actual, expected) do
    :erlang.error({:mismatched_terminal_notification, tag, actual, expected})
  end

  defp assert_no_post_unsubscribe_delivery(tag) do
    receive do
      {msg_tag, _unexpected} ->
        if msg_tag == tag do
          :erlang.error({:post_unsubscribe_delivery, tag})
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      unexpected ->
        :erlang.error({:unexpected_message, tag, unexpected})
    after
      0 -> :ok
    end
  end

  defp drain_subscribed(tag, seen_terminal) do
    receive do
      {msg_tag, {:attached, %Device{}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, seen_terminal)
          else
            :erlang.error({:event_after_terminal, tag, seen_terminal})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:detached, %Device{}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, seen_terminal)
          else
            :erlang.error({:event_after_terminal, tag, seen_terminal})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, :closed} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, :closed)
          else
            :erlang.error({:duplicate_terminal_notification, tag, seen_terminal, :closed})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, :usbmux_error)
          else
            :erlang.error({:duplicate_terminal_notification, tag, seen_terminal, :usbmux_error})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, unexpected} ->
        :erlang.error({:unexpected_notification, msg_tag, unexpected})

      unexpected ->
        :erlang.error({:unexpected_message, tag, unexpected})
    after
      0 -> seen_terminal
    end
  end
end

defmodule Cordial.MonitorLawStartingUnsubscribeClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error}
  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, tag) do
    %{monitor: monitor, tag: tag, step: :subscribe, terminal: nil}
  end

  @impl Lynx.Client
  def turn(%{step: :subscribe} = state) do
    assert_no_post_unsubscribe_delivery(state.tag)

    case Monitor.subscribe(state.monitor, state.tag, :infinity) do
      {:ok, _devices} ->
        {:ok, %{state | step: :unsubscribe}}

      {:error, %Error{} = err} ->
        _reason = assert_expected_error(err)
        assert_no_post_unsubscribe_delivery(state.tag)
        {:stop, :normal, %{state | step: :done}}
    end
  end

  def turn(%{step: :unsubscribe} = state) do
    seen_terminal = drain_subscribed(state.tag, state.terminal)
    :ok = Monitor.unsubscribe(state.monitor, state.tag, :infinity)
    # Erlang preserves point-to-point FIFO from Monitor to this client, so any
    # notification emitted before handle_call(:unsubscribe) is already queued
    # ahead of the :ok reply. Draining here leaves only post-unsubscribe
    # deliveries to be caught on the next turn after subsequent peer events.
    final_terminal = drain_subscribed(state.tag, seen_terminal)
    {:ok, %{state | step: :verify, terminal: final_terminal}}
  end

  def turn(%{step: :verify} = state) do
    case Monitor.devices(state.monitor, :infinity) do
      {:ok, _devices} ->
        assert_no_terminal(state.tag, state.terminal)
        assert_no_post_unsubscribe_delivery(state.tag)
        {:stop, :normal, %{state | step: :done}}

      {:error, %Error{} = err} ->
        reason = assert_expected_error(err)
        assert_optional_terminal(state.tag, state.terminal, reason)
        assert_no_post_unsubscribe_delivery(state.tag)
        {:stop, :normal, %{state | step: :done}}
    end
  end

  defp assert_expected_error(%Error{reason: :closed, detail: nil}), do: :closed

  defp assert_expected_error(%Error{reason: :usbmux_error, detail: :bad_command}),
    do: :usbmux_error

  defp assert_expected_error(other), do: :erlang.error({:unexpected_error, other})

  defp assert_no_terminal(_tag, nil), do: :ok

  defp assert_no_terminal(tag, seen_terminal) do
    :erlang.error({:alive_after_terminal_notification, tag, seen_terminal})
  end

  defp assert_optional_terminal(_tag, nil, _expected), do: :ok
  defp assert_optional_terminal(_tag, expected, expected), do: :ok

  defp assert_optional_terminal(tag, actual, expected) do
    :erlang.error({:mismatched_terminal_notification, tag, actual, expected})
  end

  defp assert_no_post_unsubscribe_delivery(tag) do
    receive do
      {msg_tag, _unexpected} ->
        if msg_tag == tag do
          :erlang.error({:post_unsubscribe_delivery, tag})
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      unexpected ->
        :erlang.error({:unexpected_message, tag, unexpected})
    after
      0 -> :ok
    end
  end

  defp drain_subscribed(tag, seen_terminal) do
    receive do
      {msg_tag, {:attached, %Device{}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, seen_terminal)
          else
            :erlang.error({:event_after_terminal, tag, seen_terminal})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:detached, %Device{}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, seen_terminal)
          else
            :erlang.error({:event_after_terminal, tag, seen_terminal})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, :closed} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, :closed)
          else
            :erlang.error({:duplicate_terminal_notification, tag, seen_terminal, :closed})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}} ->
        if msg_tag == tag do
          if seen_terminal == nil do
            drain_subscribed(tag, :usbmux_error)
          else
            :erlang.error({:duplicate_terminal_notification, tag, seen_terminal, :usbmux_error})
          end
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, unexpected} ->
        :erlang.error({:unexpected_notification, msg_tag, unexpected})

      unexpected ->
        :erlang.error({:unexpected_message, tag, unexpected})
    after
      0 -> seen_terminal
    end
  end
end

defmodule Cordial.MonitorLawDelayedReachClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor

  @listen_ack {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}
  @listen_reject {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 1}}}

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, mode) do
    %{
      monitor: monitor,
      mode: mode,
      saw_attached?: false,
      saw_detached?: false,
      saw_closed?: false,
      saw_listen_error?: false,
      saw_sub2_events?: false,
      saw_sub2_terminal?: false,
      saw_rejected_call?: false,
      verified_no_post_unsub?: false
    }
  end

  @impl Lynx.Client
  def turn(%{mode: :delayed_ack, monitor: monitor} = state) do
    {:ok, []} = Monitor.devices(monitor, :infinity)
    {:ok, []} = Monitor.subscribe(monitor, :delayed_ack, :infinity)

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @listen_ack)
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @attach_dev1)
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @detach_dev1)
        :ok
      end)

    saw_attached? =
      receive do
        {:delayed_ack, {:attached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    saw_detached? =
      receive do
        {:delayed_ack, {:detached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    :ok = Monitor.unsubscribe(monitor, :delayed_ack, :infinity)

    {:stop, :normal, %{state | saw_attached?: saw_attached?, saw_detached?: saw_detached?}}
  end

  def turn(%{mode: :reject_listen, monitor: monitor} = state) do
    {:ok, []} = Monitor.devices(monitor, :infinity)
    {:ok, []} = Monitor.subscribe(monitor, :reject_sub1, :infinity)
    parent = self()

    {sub2_pid, sub2_mon} =
      spawn_monitor(fn ->
        {:ok, []} = Monitor.subscribe(monitor, :reject_sub2, :infinity)
        Kernel.send(parent, {:sub2_subscribed, self()})

        receive do
          {:reject_sub2, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}} ->
            :ok

          other ->
            :erlang.error({:unexpected_terminal_message, :reject_sub2, other})
        end

        {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
          Monitor.devices(monitor, :infinity)

        assert_no_extra_messages(:reject_sub2)
        :ok
      end)

    receive do
      {:sub2_subscribed, ^sub2_pid} -> :ok
    end

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @listen_reject)
        :ok
      end)

    saw_listen_error? =
      receive do
        {:reject_sub1, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}} -> true
      end

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    receive do
      {:DOWN, ^sub2_mon, :process, ^sub2_pid, :normal} -> :ok
    end

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.devices(monitor, :infinity)

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.subscribe(monitor, :reject_sub1, :infinity)

    assert_no_extra_messages(:reject_sub1)

    {:stop, :normal,
     %{
       state
       | saw_listen_error?: saw_listen_error?,
         saw_sub2_terminal?: true,
         saw_rejected_call?: true
     }}
  end

  def turn(%{mode: :drop_starting, monitor: monitor} = state) do
    {:ok, []} = Monitor.subscribe(monitor, :drop_sub1, :infinity)
    parent = self()

    {sub2_pid, sub2_mon} =
      spawn_monitor(fn ->
        {:ok, []} = Monitor.subscribe(monitor, :drop_sub2, :infinity)
        Kernel.send(parent, {:sub2_subscribed, self()})

        receive do
          {:drop_sub2, :closed} ->
            :ok

          other ->
            :erlang.error({:unexpected_terminal_message, :drop_sub2, other})
        end

        {:error, %Error{reason: :closed, detail: nil}} = Monitor.devices(monitor, :infinity)
        assert_no_extra_messages(:drop_sub2)
        :ok
      end)

    receive do
      {:sub2_subscribed, ^sub2_pid} -> :ok
    end

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.drop(monitor, :manual_sock)
        :ok
      end)

    saw_closed? =
      receive do
        {:drop_sub1, :closed} -> true
      end

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    receive do
      {:DOWN, ^sub2_mon, :process, ^sub2_pid, :normal} -> :ok
    end

    {:error, %Error{reason: :closed, detail: nil}} = Monitor.devices(monitor, :infinity)

    {:error, %Error{reason: :closed, detail: nil}} =
      Monitor.subscribe(monitor, :drop_sub1, :infinity)

    assert_no_extra_messages(:drop_sub1)

    {:stop, :normal,
     %{state | saw_closed?: saw_closed?, saw_sub2_terminal?: true, saw_rejected_call?: true}}
  end

  def turn(%{mode: :unsub_delayed_ack, monitor: monitor} = state) do
    {:ok, []} = Monitor.subscribe(monitor, :unsub_ack, :infinity)
    parent = self()

    {sub2_pid, sub2_mon} =
      spawn_monitor(fn ->
        {:ok, []} = Monitor.subscribe(monitor, :keep_ack, :infinity)
        Kernel.send(parent, {:sub2_subscribed, self()})

        receive do
          {:keep_ack, {:attached, %Device{id: 1, udid: udid}}} ->
            if udid != "UDID-1", do: :erlang.error({:unexpected_udid, :keep_ack, udid})

          other ->
            :erlang.error({:unexpected_event, :keep_ack, other})
        end

        receive do
          {:keep_ack, {:detached, %Device{id: 1, udid: udid}}} ->
            if udid != "UDID-1", do: :erlang.error({:unexpected_udid, :keep_ack, udid})

          other ->
            :erlang.error({:unexpected_event, :keep_ack, other})
        end

        :ok = Monitor.unsubscribe(monitor, :keep_ack, :infinity)
        assert_no_extra_messages(:keep_ack)
        :ok
      end)

    receive do
      {:sub2_subscribed, ^sub2_pid} -> :ok
    end

    :ok = Monitor.unsubscribe(monitor, :unsub_ack, :infinity)
    assert_no_post_unsubscribe_delivery(:unsub_ack)

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @listen_ack)
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @attach_dev1)
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @detach_dev1)
        :ok
      end)

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    receive do
      {:DOWN, ^sub2_mon, :process, ^sub2_pid, :normal} -> :ok
    end

    {:ok, []} = Monitor.devices(monitor, :infinity)
    assert_no_post_unsubscribe_delivery(:unsub_ack)

    {:stop, :normal, %{state | saw_sub2_events?: true, verified_no_post_unsub?: true}}
  end

  def turn(%{mode: :unsub_reject_listen, monitor: monitor} = state) do
    {:ok, []} = Monitor.subscribe(monitor, :unsub_reject, :infinity)
    parent = self()

    {sub2_pid, sub2_mon} =
      spawn_monitor(fn ->
        {:ok, []} = Monitor.subscribe(monitor, :keep_reject, :infinity)
        Kernel.send(parent, {:sub2_subscribed, self()})

        receive do
          {:keep_reject, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}} ->
            :ok

          other ->
            :erlang.error({:unexpected_terminal_message, :keep_reject, other})
        end

        {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
          Monitor.devices(monitor, :infinity)

        assert_no_extra_messages(:keep_reject)
        :ok
      end)

    receive do
      {:sub2_subscribed, ^sub2_pid} -> :ok
    end

    :ok = Monitor.unsubscribe(monitor, :unsub_reject, :infinity)
    assert_no_post_unsubscribe_delivery(:unsub_reject)

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.push(monitor, :manual_sock, @listen_reject)
        :ok
      end)

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    receive do
      {:DOWN, ^sub2_mon, :process, ^sub2_pid, :normal} -> :ok
    end

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.devices(monitor, :infinity)

    assert_no_post_unsubscribe_delivery(:unsub_reject)

    {:stop, :normal, %{state | saw_sub2_terminal?: true, verified_no_post_unsub?: true}}
  end

  def turn(%{mode: :unsub_drop_starting, monitor: monitor} = state) do
    {:ok, []} = Monitor.subscribe(monitor, :unsub_drop, :infinity)
    parent = self()

    {sub2_pid, sub2_mon} =
      spawn_monitor(fn ->
        {:ok, []} = Monitor.subscribe(monitor, :keep_drop, :infinity)
        Kernel.send(parent, {:sub2_subscribed, self()})

        receive do
          {:keep_drop, :closed} ->
            :ok

          other ->
            :erlang.error({:unexpected_terminal_message, :keep_drop, other})
        end

        {:error, %Error{reason: :closed, detail: nil}} = Monitor.devices(monitor, :infinity)
        assert_no_extra_messages(:keep_drop)
        :ok
      end)

    receive do
      {:sub2_subscribed, ^sub2_pid} -> :ok
    end

    :ok = Monitor.unsubscribe(monitor, :unsub_drop, :infinity)
    assert_no_post_unsubscribe_delivery(:unsub_drop)

    {peer_pid, peer_mon} =
      spawn_monitor(fn ->
        :ok = MonitorLawDirectTransport.drop(monitor, :manual_sock)
        :ok
      end)

    receive do
      {:DOWN, ^peer_mon, :process, ^peer_pid, :normal} -> :ok
    end

    receive do
      {:DOWN, ^sub2_mon, :process, ^sub2_pid, :normal} -> :ok
    end

    {:error, %Error{reason: :closed, detail: nil}} = Monitor.devices(monitor, :infinity)
    assert_no_post_unsubscribe_delivery(:unsub_drop)

    {:stop, :normal, %{state | saw_sub2_terminal?: true, verified_no_post_unsub?: true}}
  end

  def turn(%{mode: :sync_ack, monitor: monitor} = state) do
    {:ok, []} = Monitor.subscribe(monitor, :sync_ack, :infinity)
    :ok = MonitorLawDirectTransport.push(monitor, :sync_ack_sock, @attach_dev1)
    :ok = MonitorLawDirectTransport.push(monitor, :sync_ack_sock, @detach_dev1)

    saw_attached? =
      receive do
        {:sync_ack, {:attached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    saw_detached? =
      receive do
        {:sync_ack, {:detached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    :ok = Monitor.unsubscribe(monitor, :sync_ack, :infinity)

    {:stop, :normal, %{state | saw_attached?: saw_attached?, saw_detached?: saw_detached?}}
  end

  def turn(%{mode: :sync_reject_connect, monitor: monitor} = state) do
    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.connect(monitor, :sync_reject, :infinity)

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.devices(monitor, :infinity)

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.subscribe(monitor, :sync_reject, :infinity)

    {:stop, :normal, %{state | saw_listen_error?: true, saw_rejected_call?: true}}
  end

  defp assert_no_extra_messages(tag) do
    receive do
      unexpected ->
        :erlang.error({:unexpected_extra_message, tag, unexpected})
    after
      0 -> :ok
    end
  end

  defp assert_no_post_unsubscribe_delivery(tag) do
    receive do
      {msg_tag, _unexpected} ->
        if msg_tag == tag do
          :erlang.error({:post_unsubscribe_delivery, tag})
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      unexpected ->
        :erlang.error({:unexpected_message, tag, unexpected})
    after
      0 -> :ok
    end
  end
end

defmodule Cordial.MonitorLawCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  alias Cordial.Error
  alias Cordial.Machine.DeviceRegistry

  @impl Lynx.Collector
  def init(initial_phase) do
    %{
      phase: initial_phase,
      close_reason: nil,
      registry: DeviceRegistry.new(),
      subscribers: [],
      subscribed_while_starting?: false,
      snapshot_ok?: true,
      unexpected_down?: false
    }
  end

  @impl Lynx.Collector
  def collect({:call, {:subscribe, tag}, {:ok, devices}, {pid, _ref}}, history) do
    ok? =
      history.snapshot_ok? and
        (history.phase == :starting or history.phase == :listening) and
        devices == DeviceRegistry.list(history.registry)

    next_subs =
      if has_pair?(history.subscribers, pid, tag) do
        history.subscribers
      else
        [{pid, tag} | history.subscribers]
      end

    %{
      history
      | subscribers: next_subs,
        subscribed_while_starting?:
          history.subscribed_while_starting? or history.phase == :starting,
        snapshot_ok?: ok?
    }
  end

  def collect({:call, {:subscribe, _tag}, {:error, %Error{reason: reason}}, _from}, history) do
    ok? =
      history.snapshot_ok? and history.phase == :closed and reason == history.close_reason

    %{history | snapshot_ok?: ok?}
  end

  def collect({:call, :devices, {:ok, devices}, _from}, history) do
    ok? =
      history.snapshot_ok? and
        (history.phase == :starting or history.phase == :listening) and
        devices == DeviceRegistry.list(history.registry)

    %{history | snapshot_ok?: ok?}
  end

  def collect({:call, :devices, {:error, %Error{reason: reason}}, _from}, history) do
    ok? =
      history.snapshot_ok? and history.phase == :closed and reason == history.close_reason

    %{history | snapshot_ok?: ok?}
  end

  def collect({:call, {:unsubscribe, tag}, :ok, {pid, _ref}}, history) do
    %{history | subscribers: remove_pair(history.subscribers, pid, tag)}
  end

  def collect(
        {:info, {:DOWN, _ref, :process, _pid, _reason}, _sender},
        %{phase: :closed} = history
      ) do
    %{history | unexpected_down?: true}
  end

  def collect({:info, {:DOWN, _ref, :process, pid, _reason}, _sender}, history) do
    if has_pid?(history.subscribers, pid) do
      %{history | subscribers: remove_pid(history.subscribers, pid)}
    else
      %{history | unexpected_down?: true}
    end
  end

  def collect(
        {:info, {:direct_transport, sock, {:data, {:tuple_frame, frame}}}, _sender},
        %{phase: :starting} = history
      )
      when sock == :direct_sock or sock == :manual_sock do
    case frame do
      %{tag: 1, payload: %{"MessageType" => msg_type, "Number" => code}} when is_integer(code) ->
        cond do
          msg_type == "Result" and code == 0 ->
            %{history | phase: :listening}

          msg_type == "Result" ->
            %{history | phase: :closed, close_reason: :usbmux_error, subscribers: []}

          true ->
            %{history | phase: :closed, close_reason: :invalid_frame, subscribers: []}
        end

      _other ->
        %{history | phase: :closed, close_reason: :invalid_frame, subscribers: []}
    end
  end

  def collect(
        {:info, {:direct_transport, sock, {:data, {:tuple_frame, %{payload: payload}}}}, _sender},
        %{phase: :listening} = history
      )
      when (sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock) and
             is_map(payload) do
    endpoint =
      cond do
        sock == :direct_sock -> :direct
        sock == :manual_sock -> :manual
        true -> :sync_ack
      end

    origin = %{endpoint: endpoint, transport: Cordial.MonitorLawDirectTransport}

    next_reg =
      case DeviceRegistry.apply_event(history.registry, payload, origin) do
        {:attached, _dev, reg} -> reg
        {:detached, _dev, reg} -> reg
        {:ignore, reg} -> reg
      end

    %{history | registry: next_reg}
  end

  def collect({:info, {:direct_transport, _sock, :closed}, _sender}, %{phase: :closed} = history) do
    history
  end

  def collect({:info, {:direct_transport, sock, :closed}, _sender}, history)
      when sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock do
    %{history | phase: :closed, close_reason: :closed, subscribers: []}
  end

  def collect(
        {:info, {:direct_transport, _sock, {:error, _reason}}, _sender},
        %{phase: :closed} = history
      ) do
    history
  end

  def collect({:info, {:direct_transport, sock, {:error, _reason}}, _sender}, history)
      when sock == :direct_sock or sock == :manual_sock or sock == :sync_ack_sock do
    %{history | phase: :closed, close_reason: :transport_error, subscribers: []}
  end

  def collect(_event, history) do
    history
  end

  defp has_pair?([], _pid, _tag), do: false
  defp has_pair?([{pid, tag} | _rest], pid, tag), do: true
  defp has_pair?([_other | rest], pid, tag), do: has_pair?(rest, pid, tag)

  defp has_pid?([], _pid), do: false
  defp has_pid?([{pid, _tag} | _rest], pid), do: true
  defp has_pid?([_other | rest], pid), do: has_pid?(rest, pid)

  defp remove_pair([], _pid, _tag), do: []
  defp remove_pair([{pid, tag} | rest], pid, tag), do: rest
  defp remove_pair([entry | rest], pid, tag), do: [entry | remove_pair(rest, pid, tag)]

  defp remove_pid([], _pid), do: []
  defp remove_pid([{pid, _tag} | rest], pid), do: remove_pid(rest, pid)
  defp remove_pid([entry | rest], pid), do: [entry | remove_pid(rest, pid)]
end

defmodule Cordial.MonitorLawConnectNotifyClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor
  alias Cordial.Test.TupleCodec

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @impl Lynx.Client
  def init(_servers, mode) do
    %{mode: mode, ok?: false}
  end

  @impl Lynx.Client
  def turn(%{mode: :sync_ack} = state) do
    ref = make_ref()

    {:ok, monitor} =
      GenServer.start_link(Monitor,
        transport: MonitorLawDirectTransport,
        codec: TupleCodec,
        endpoint: :sync_ack,
        await_listen?: true,
        timeout: :infinity,
        connect_notify: {self(), ref}
      )

    receive do
      {^ref, :connected} -> :ok
    end

    assert_no_extra_notify(ref)

    {:ok, []} = Monitor.subscribe(monitor, :async_sub, :infinity)
    :ok = MonitorLawDirectTransport.push(monitor, :sync_ack_sock, @attach_dev1)

    saw_attached? =
      receive do
        {:async_sub, {:attached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    :ok = Monitor.unsubscribe(monitor, :async_sub, :infinity)
    :ok = GenServer.stop(monitor, :normal, :infinity)
    assert_no_extra_notify(ref)

    {:stop, :normal, %{state | ok?: saw_attached?}}
  end

  def turn(%{mode: :sync_reject} = state) do
    ref = make_ref()

    {:ok, monitor} =
      GenServer.start_link(Monitor,
        transport: MonitorLawDirectTransport,
        codec: TupleCodec,
        endpoint: :sync_reject,
        await_listen?: true,
        stop_on_close?: false,
        timeout: :infinity,
        connect_notify: {self(), ref}
      )

    saw_error? =
      receive do
        {^ref, {:connect_error, %Error{reason: :usbmux_error, detail: :bad_command}}} -> true
      end

    assert_no_extra_notify(ref)

    {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
      Monitor.devices(monitor, :infinity)

    :ok = GenServer.stop(monitor, :normal, :infinity)
    assert_no_extra_notify(ref)

    {:stop, :normal, %{state | ok?: saw_error?}}
  end

  defp assert_no_extra_notify(ref) do
    receive do
      {^ref, unexpected} -> :erlang.error({:duplicate_connect_notify, unexpected})
    after
      0 -> :ok
    end
  end
end

defmodule Cordial.MonitorLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    Error,
    MonitorLawClient,
    MonitorLawCloseReachClient,
    MonitorLawCollector,
    MonitorLawConnectNotifyClient,
    MonitorLawDelayedReachClient,
    MonitorLawDirectTransport,
    MonitorLawMultiTagClient,
    MonitorLawPeer,
    MonitorLawReachClient,
    MonitorLawStartingClient,
    MonitorLawStartingUnsubscribeClient
  }

  alias Cordial.Server.Monitor
  alias Cordial.Test.TupleCodec

  @direct_monitor_opts [
    transport: MonitorLawDirectTransport,
    codec: TupleCodec,
    endpoint: :direct
  ]

  @manual_monitor_opts [
    transport: MonitorLawDirectTransport,
    codec: TupleCodec,
    endpoint: :manual
  ]

  @sync_ack_monitor_opts [
    transport: MonitorLawDirectTransport,
    codec: TupleCodec,
    endpoint: :sync_ack,
    await_listen?: true,
    timeout: :infinity
  ]

  @sync_idle_monitor_opts [
    transport: MonitorLawDirectTransport,
    codec: TupleCodec,
    await_listen?: true,
    timeout: :infinity
  ]

  @doc false
  def strip_refs([]), do: []
  def strip_refs([{pid, tag, _ref} | rest]), do: [{pid, tag} | strip_refs(rest)]

  @doc false
  def valid_entries?([]), do: true

  def valid_entries?([{pid, _tag, ref} | rest]) do
    is_pid(pid) and is_reference(ref) and valid_entries?(rest)
  end

  def valid_entries?(_), do: false

  @doc false
  def unique_pairs?([]), do: true

  def unique_pairs?([{pid, tag, _ref} | rest]) do
    not contains_pair?(rest, pid, tag) and unique_pairs?(rest)
  end

  @doc false
  def contains_pair?([], _pid, _tag), do: false
  def contains_pair?([{pid, tag, _ref} | _rest], pid, tag), do: true
  def contains_pair?([_other | rest], pid, tag), do: contains_pair?(rest, pid, tag)

  @doc false
  def closed_state_consistent?(
        %{phase: :closed, subscribers: [], socket: nil, error: %Error{reason: reason}},
        %{close_reason: close_reason}
      ) do
    reason == close_reason
  end

  def closed_state_consistent?(
        %{phase: phase, socket: sock, error: nil},
        %{close_reason: nil}
      )
      when phase == :starting or phase == :listening do
    sock != nil
  end

  def closed_state_consistent?(_state, _history), do: false

  @doc false
  def consistent?(state, history) do
    history.snapshot_ok? and
      not history.unexpected_down? and
      closed_state_consistent?(state, history) and
      state.phase == history.phase and
      state.registry == history.registry and
      valid_entries?(state.subscribers) and
      unique_pairs?(state.subscribers) and
      strip_refs(state.subscribers) == history.subscribers
  end

  @doc false
  def no_leaks?([%{state: state, history: history}]) do
    state.subscribers == [] and history.subscribers == [] and history.snapshot_ok? and
      not history.unexpected_down?
  end

  @doc false
  def closed_delivered?(
        [%{state: %{saw_closed?: true}}],
        [
          %{
            state: %{phase: :closed, subscribers: []},
            history: %{snapshot_ok?: true, unexpected_down?: false}
          }
        ]
      ),
      do: true

  def closed_delivered?(_clients, _servers), do: false

  @doc false
  def delayed_ack_reached?(
        [%{state: %{saw_attached?: true, saw_detached?: true}}],
        [
          %{
            state: %{phase: :listening, subscribers: []},
            history: %{
              subscribed_while_starting?: true,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def delayed_ack_reached?(_clients, _servers), do: false

  @doc false
  def rejected_listen_reached?(
        [
          %{state: %{saw_listen_error?: true, saw_sub2_terminal?: true, saw_rejected_call?: true}}
        ],
        [
          %{
            state: %{
              phase: :closed,
              subscribers: [],
              error: %Error{reason: :usbmux_error, detail: :bad_command}
            },
            history: %{
              subscribed_while_starting?: true,
              close_reason: :usbmux_error,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def rejected_listen_reached?(_clients, _servers), do: false

  @doc false
  def drop_starting_reached?(
        [%{state: %{saw_closed?: true, saw_sub2_terminal?: true, saw_rejected_call?: true}}],
        [
          %{
            state: %{
              phase: :closed,
              subscribers: [],
              error: %Error{reason: :closed, detail: nil}
            },
            history: %{
              subscribed_while_starting?: true,
              close_reason: :closed,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def drop_starting_reached?(_clients, _servers), do: false

  @doc false
  def unsub_delayed_ack_reached?(
        [%{state: %{saw_sub2_events?: true, verified_no_post_unsub?: true}}],
        [
          %{
            state: %{phase: :listening, subscribers: []},
            history: %{
              subscribed_while_starting?: true,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def unsub_delayed_ack_reached?(_clients, _servers), do: false

  @doc false
  def unsub_rejected_listen_reached?(
        [%{state: %{saw_sub2_terminal?: true, verified_no_post_unsub?: true}}],
        [
          %{
            state: %{
              phase: :closed,
              subscribers: [],
              error: %Error{reason: :usbmux_error, detail: :bad_command}
            },
            history: %{
              subscribed_while_starting?: true,
              close_reason: :usbmux_error,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def unsub_rejected_listen_reached?(_clients, _servers), do: false

  @doc false
  def unsub_drop_starting_reached?(
        [%{state: %{saw_sub2_terminal?: true, verified_no_post_unsub?: true}}],
        [
          %{
            state: %{
              phase: :closed,
              subscribers: [],
              error: %Error{reason: :closed, detail: nil}
            },
            history: %{
              subscribed_while_starting?: true,
              close_reason: :closed,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def unsub_drop_starting_reached?(_clients, _servers), do: false

  @doc false
  def sync_ack_reached?(
        [%{state: %{saw_attached?: true, saw_detached?: true}}],
        [
          %{
            state: %{phase: :listening, subscribers: []},
            history: %{
              subscribed_while_starting?: false,
              snapshot_ok?: true,
              unexpected_down?: false
            }
          }
        ]
      ),
      do: true

  def sync_ack_reached?(_clients, _servers), do: false

  @doc false
  def sync_reject_reached?(
        [%{state: %{saw_listen_error?: true, saw_rejected_call?: true}}],
        [
          %{
            state: %{
              phase: :closed,
              socket: nil,
              subscribers: [],
              error: %Error{reason: :usbmux_error, detail: :bad_command}
            }
          }
        ]
      ),
      do: true

  def sync_reject_reached?(_clients, _servers), do: false

  laws "Server.Monitor" do
    postlude "postlude/monitor"

    dynamic &MonitorLawDirectTransport.connect/2
    dynamic &MonitorLawDirectTransport.send/3
    dynamic &MonitorLawDirectTransport.recv/3
    dynamic &MonitorLawDirectTransport.setopts/2
    dynamic &MonitorLawDirectTransport.close/1
    dynamic &MonitorLawDirectTransport.handle_msg/2

    dynamic &TupleCodec.new/1
    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/2

    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.NullFrame
    cutoff Cordial.Wire.AFCFrame
    cutoff &Cordial.Wire.Buffer.feed/2
    cutoff &:erlang.monotonic_time/1

    # Delivery sanity law: confirms a subscriber genuinely receives both
    # {:attached, %Device{}} and {:detached, %Device{}} notifications.
    server_law monitor_delivers_attach_and_detach_events,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawReachClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      ensures:
        match?(
          [%{state: %{saw_attached?: true, saw_detached?: true}}],
          clients.subscribers
        ),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Terminal closure delivery law: confirms an active subscriber receives
    # {tag, :closed} when the stream drops and subscriber monitors are cleared
    # (no post-close {:DOWN, ...} arrives when the subscriber exits).
    server_law monitor_delivers_closed_event,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawCloseReachClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: closed_delivered?(clients.subscribers, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Synchronous Listen handshake (production `await_listen?: true` path):
    # confirms `init/1` completes the Listen Result 0 handshake before entering
    # `:listening` and delivering attach/detach events.
    server_law monitor_await_listen_starts_in_listening_and_delivers_events,
      servers: [
        monitor: {Monitor, @sync_ack_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :sync_ack}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :listening},
      invariants: [monitor: consistent?(state, history)],
      ensures: sync_ack_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Synchronous Listen rejection (`await_listen?: true`): confirms a non-zero
    # Listen Result during `connect/3` closes the socket, returns
    # `%Error{reason: :usbmux_error, detail: :bad_command}`, and preserves the
    # error for subsequent calls.
    server_law monitor_await_listen_rejects_and_preserves_error,
      servers: [
        monitor: {Monitor, @sync_idle_monitor_opts}
      ],
      clients: [
        caller: {MonitorLawDelayedReachClient, :sync_reject_connect}
      ],
      bound: [turns: 1, instances: 1],
      ensures: sync_reject_reached?(clients.caller, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Delayed Listen ack reachability: Listen is NOT pre-queued in init; a
    # subscriber queries devices and subscribes while Monitor is :starting,
    # then a separate peer process sends Result 0 and attach/detach events.
    server_law monitor_delayed_listen_ack_delivers_events,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :delayed_ack}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: delayed_ack_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Rejected Listen reachability: Listen is NOT pre-queued in init; two live
    # subscribers subscribe under distinct tags while Monitor is :starting,
    # then a separate peer process sends a non-zero Result rejection. Verifies
    # each subscriber receives exactly one correctly tagged
    # {:error, %Error{reason: :usbmux_error, detail: :bad_command}} notification
    # (no missing or duplicate terminal events), subsequent calls fail, and the
    # server closes and demonitors subscribers cleanly (no post-close :DOWN when
    # notified subscribers exit).
    server_law monitor_rejected_listen_notifies_and_closes,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :reject_listen}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: rejected_listen_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Peer drop while :starting reachability: Listen is NOT pre-queued in init;
    # two live subscribers subscribe under distinct tags while Monitor is
    # :starting, then a separate peer process drops the stream. Verifies each
    # subscriber receives exactly one correctly tagged :closed notification (no
    # missing or duplicate terminal events), subsequent calls fail, and the
    # server closes and demonitors subscribers cleanly (no post-close :DOWN when
    # notified subscribers exit).
    server_law monitor_drop_while_starting_notifies_and_closes,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :drop_starting}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: drop_starting_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Starting-phase post-unsubscribe reachability (delayed Listen Result 0 +
    # hotplug): client subscribes during :starting, unsubscribes while still
    # :starting, stays alive while peer sends Result 0 + Attached + Detached
    # (confirmed delivered to a live sibling subscriber), synchronizes with
    # Monitor via devices/2 as a FIFO barrier, and asserts no post-unsubscribe
    # delivery arrived under the old tag.
    server_law monitor_starting_unsubscribe_suppresses_delayed_ack_and_hotplug,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :unsub_delayed_ack}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: unsub_delayed_ack_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Starting-phase post-unsubscribe reachability (Listen rejection): client
    # subscribes during :starting, unsubscribes while still :starting, stays
    # alive while peer sends a non-zero Result rejection (confirmed delivered
    # to a live sibling subscriber), synchronizes with Monitor via devices/2
    # as a FIFO barrier, and asserts no post-unsubscribe delivery arrived under
    # the old tag.
    server_law monitor_starting_unsubscribe_suppresses_rejected_listen,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :unsub_reject_listen}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: unsub_rejected_listen_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Starting-phase post-unsubscribe reachability (peer drop during :starting):
    # client subscribes during :starting, unsubscribes while still :starting,
    # stays alive while peer drops the stream (confirmed delivered to a live
    # sibling subscriber), synchronizes with Monitor via devices/2 as a FIFO
    # barrier, and asserts no post-unsubscribe delivery arrived under the old
    # tag.
    server_law monitor_starting_unsubscribe_suppresses_starting_drop,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        subscriber: {MonitorLawDelayedReachClient, :unsub_drop_starting}
      ],
      bound: [turns: 1, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: unsub_drop_starting_reached?(clients.subscriber, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded 3-turn starting-phase post-unsubscribe interleaving law:
    # subscriber executes subscribe -> unsubscribe -> FIFO barrier (devices/2)
    # + assert_no_post_unsubscribe_delivery/1 interleaved with every peer
    # outcome (Result 0 + Attached/Detached/drop, non-zero Result rejection,
    # :starting drop, or unanswered Listen). Exercises post-unsubscribe
    # suppression across all starting-phase and transition schedules while
    # keeping state space compact.
    server_law monitor_starting_unsubscribe_interleavings_no_post_unsubscribe_delivery,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        peer: {MonitorLawPeer, nil},
        subscriber: {MonitorLawStartingUnsubscribeClient, :unsub}
      ],
      bound: [turns: 3, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded delayed/rejected Listen interleaving law (turns: 2, instances: 1):
    # Listen is NOT pre-queued in init; a separate peer client nondeterministically
    # sends Result 0 (then hotplug events or drop), sends a non-zero Result
    # rejection, drops while :starting, or leaves Listen unanswered — interleaved
    # with concurrent subscribers calling subscribe/2, devices/1, unsubscribe/2,
    # or crashing. Verifies monitor invariants (including no post-close or
    # unexpected :DOWN deliveries), exact-once correctly tagged terminal delivery
    # for subscribers observing closure, and zero leaked subscribers/monitors.
    server_law monitor_bounded_delayed_listen_interleavings_and_cleanup,
      servers: [
        monitor: {Monitor, @manual_monitor_opts}
      ],
      clients: [
        peer: {MonitorLawPeer, nil},
        sub1: {MonitorLawStartingClient, :sub1},
        sub2: {MonitorLawStartingClient, :sub2}
      ],
      bound: [turns: 2, instances: 1],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded server_law (turns: 2, instances: 2): verifies :ensures no leaked
    # subscribers or monitors remain after subscribe, duplicate-subscribe,
    # unsubscribe, crash, attach/detach, and stream-close interleavings.
    server_law monitor_bounded_no_leaked_subscribers,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers:
          {MonitorLawClient,
           [tag: :sub, event_step: :emit, allow_dup?: true, allow_drop?: true, allow_crash?: true]}
      ],
      bound: [turns: 2, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded multi-tag server_law (turns: 2, instances: 2): verifies scoping
    # by {caller_pid, tag} when one PID subscribes under multiple tags (:t1, :t2),
    # unsubscribes one tag, or crashes, leaving no leaked subscribers/monitors.
    server_law monitor_bounded_multi_tag_cleanup,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawMultiTagClient, nil}
      ],
      bound: [turns: 2, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Asynchronous startup connect via `connect_notify` + `handle_continue/2`
    # (success path): delivers `{ref, :connected}` exactly once, enters
    # `:listening`, delivers hotplug events, and stops cleanly.
    server_law monitor_connect_notify_connected_once,
      servers: [],
      clients: [
        caller: {MonitorLawConnectNotifyClient, :sync_ack}
      ],
      bound: [turns: 1, instances: 1],
      ensures: match?([%{state: %{ok?: true}}], clients.caller),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Asynchronous startup connect via `connect_notify` + `handle_continue/2`
    # (rejection path): delivers `{ref, {:connect_error, err}}` exactly once,
    # preserves `:usbmux_error` for subsequent calls, and stops cleanly.
    server_law monitor_connect_notify_error_once,
      servers: [],
      clients: [
        caller: {MonitorLawConnectNotifyClient, :sync_reject}
      ],
      bound: [turns: 1, instances: 1],
      ensures: match?([%{state: %{ok?: true}}], clients.caller),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Unbounded turns server_law (turns: :infinity, instances: 2) with
    # Lynx.Collector: verifies subscriber set & device registry stay consistent
    # with history at every step forever, no post-unsubscribe deliveries occur,
    # and no deadlocks or starvation occur.
    server_law monitor_unbounded_consistent_and_deadlock_free,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers:
          {MonitorLawClient,
           [
             tag: :sub,
             event_step: :emit,
             allow_dup?: true,
             allow_drop?: false,
             allow_crash?: true
           ]}
      ],
      bound: [turns: :infinity, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """
  end
end
