defmodule Cordial.Lockdown.Conn do
  @moduledoc """
  An unauthenticated `lockdownd` connection, returned by
  `Cordial.Lockdown.connect/2`.

  A connection is a value wrapping a passive socket that belongs to the
  process that opened it. No process runs behind it. Use it from one
  process at a time, since two processes issuing requests on one
  connection would interleave their requests and replies. Hand it to another
  process with `controlling_process/2`.

  The value never changes. Once `Cordial.Lockdown.start_session/2` succeeds,
  the connection belongs to the returned `Cordial.Session` and this value is
  dead, like the TCP socket passed to `:ssl.connect/3`. Cordial does not
  detect later use of a dead value.

  The type is opaque and its layout can change between Cordial versions. A
  connection is not guaranteed to survive a hot upgrade of Cordial, so hold
  one for a short scope or reconnect after upgrading. It holds no
  credentials.
  """

  alias Cordial.{Device, Error}

  @typedoc false
  @type link :: %{
          transport: module(),
          socket: Cordial.Transport.socket(),
          device: Device.t(),
          endpoint: Cordial.Transport.endpoint(),
          max_frame_size: non_neg_integer()
        }

  @opaque t :: %__MODULE__{link: link()}

  @enforce_keys [:link]
  defstruct [:link]

  @doc false
  @spec new(link()) :: t()
  def new(link), do: %__MODULE__{link: link}

  @doc false
  @spec fetch(term()) :: {:ok, link()} | :error
  def fetch(%__MODULE__{link: link}), do: {:ok, link}
  def fetch(_other), do: :error

  @doc """
  Returns the device this connection was opened to.
  """
  @spec device(t()) :: Device.t()
  def device(%__MODULE__{link: link}), do: link.device

  @doc """
  Transfers the connection's socket to `pid`, which becomes the only process
  that may use the connection.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{link: link}, pid) when is_pid(pid) do
    transfer(link, pid)
  end

  @doc false
  @spec transfer(link(), pid()) :: :ok | {:error, Error.t()}
  def transfer(%{transport: transport, socket: socket}, pid) do
    case transport.controlling_process(socket, pid) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  @doc false
  @spec label(link()) :: String.t()
  def label(%{device: %Device{udid: udid}}) when is_binary(udid), do: udid
  def label(%{device: %Device{id: id}}), do: "device #{id}"
end

defimpl Inspect, for: Cordial.Lockdown.Conn do
  use Cordial.Boundary, classify_to: Cordial

  def inspect(conn, _opts) do
    {:ok, link} = Cordial.Lockdown.Conn.fetch(conn)
    "#Cordial.Lockdown.Conn<#{Cordial.Lockdown.Conn.label(link)}>"
  end
end
