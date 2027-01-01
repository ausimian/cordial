defmodule Cordial.RSD.RemoteXPC do
  @moduledoc false

  # Internal Layer 3 synchronous caller-driven driver for
  # `Cordial.Machine.RemoteXPC` over a short-lived passive `%Cordial.Channel{}`.
  #
  # Runs completely inside the calling process under a single absolute
  # `Cordial.Deadline` covering writes, reads, and cleanup, keeping the
  # `Cordial.RSD.Tunnel` worker free to relay IPv6 packets.
  #
  # If any outbound write fails (including a `PING` acknowledgement or
  # `WINDOW_UPDATE` emitted in the same input batch as the directory reply),
  # execution stops immediately, closes the channel, and returns a single
  # failure error without delivering any subsequent reply action.

  alias Cordial.{Channel, Deadline, Error}
  alias Cordial.Machine.RemoteXPC, as: Machine

  @default_max_frame_size 16 * 1024 * 1024

  @doc false
  @spec discover(Channel.t(), map() | nil, Deadline.t(), non_neg_integer()) ::
          {:ok, map()} | {:error, Error.t()}
  def discover(
        %Channel{} = channel,
        client_dict,
        deadline,
        max_frame_size \\ @default_max_frame_size
      )
      when (is_nil(client_dict) or is_map(client_dict)) and
             is_integer(max_frame_size) and max_frame_size >= 0 do
    case Deadline.remaining(deadline) do
      0 ->
        close_channel(channel, 0)
        {:error, Error.new(:timeout)}

      _remaining ->
        try do
          {machine, actions} = Machine.step(Machine.new(max_frame_size), {:start, client_dict})
          run_actions(actions, machine, channel, deadline, nil)
        after
          close_channel(channel, Deadline.remaining(deadline))
        end
    end
  end

  defp run_actions([], %Machine{phase: :closed}, _channel, _deadline, result) do
    result || {:error, Error.new(:closed)}
  end

  defp run_actions([], %Machine{} = machine, channel, deadline, nil) do
    event = recv_event(channel, deadline)
    {next_machine, actions} = Machine.step(machine, event)
    run_actions(actions, next_machine, channel, deadline, nil)
  end

  defp run_actions([], _machine, _channel, _deadline, result) do
    result
  end

  defp run_actions([{:send, payload} | rest], machine, channel, deadline, result) do
    case send_payload(channel, payload, deadline) do
      :ok ->
        run_actions(rest, machine, channel, deadline, result)

      {:error, err} ->
        close_channel(channel, Deadline.remaining(deadline))
        {:error, err}
    end
  end

  defp run_actions([{:reply, reply} | rest], machine, channel, deadline, _prev) do
    run_actions(rest, machine, channel, deadline, reply)
  end

  defp run_actions([:close | rest], machine, channel, deadline, result) do
    close_channel(channel, Deadline.remaining(deadline))
    run_actions(rest, machine, channel, deadline, result)
  end

  defp send_payload(channel, payload, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:error, Error.new(:timeout)}

      timeout ->
        channel
        |> Channel.send(payload, timeout)
        |> handle_send_result(deadline)
    end
  end

  defp handle_send_result(:ok, deadline) do
    if Deadline.remaining(deadline) == 0 do
      {:error, Error.new(:timeout)}
    else
      :ok
    end
  end

  defp handle_send_result({:error, err}, deadline) do
    if Deadline.remaining(deadline) == 0 do
      {:error, Error.new(:timeout)}
    else
      {:error, err}
    end
  end

  defp recv_event(channel, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        :timeout

      timeout ->
        channel
        |> Channel.recv(0, timeout)
        |> handle_recv_result(deadline)
    end
  end

  defp handle_recv_result({:ok, chunk}, deadline) do
    if Deadline.remaining(deadline) == 0, do: :timeout, else: {:data, chunk}
  end

  defp handle_recv_result({:error, %Error{reason: :timeout}}, _deadline), do: :timeout

  defp handle_recv_result({:error, %Error{reason: :closed}}, deadline) do
    if Deadline.remaining(deadline) == 0, do: :timeout, else: :closed
  end

  defp handle_recv_result({:error, %Error{} = err}, deadline) do
    if Deadline.remaining(deadline) == 0, do: :timeout, else: {:error, err}
  end

  defp close_channel(channel, timeout) do
    :ok = Channel.close(channel, timeout)
  catch
    _kind, _reason -> :ok
  end
end
