defmodule Cordial.Session do
  @moduledoc """
  An authenticated `lockdownd` session, returned by
  `Cordial.Lockdown.start_session/2` and passed to the callback of
  `Cordial.with_session/3`.

  A session is a value wrapping a passive socket that belongs to the process
  that opened it. No process runs behind it. Pass it to
  `Cordial.open_service/3`, `Cordial.Diagnostics`, `Cordial.Syslog` and the
  `Cordial.Lockdown` requests.

  ## Using a session

  Every function that accepts a session issues a request on it. Call them
  from the process that is using the session, one at a time. Two processes
  issuing requests on one session would interleave their requests and
  replies. Hand a session to another process with `controlling_process/2`.

  The value never changes. `Cordial.Lockdown.stop_session/2` and
  `Cordial.Lockdown.close/1` close the socket, and every later request on
  the value returns a `:closed` error. A timeout or transport failure during
  a request closes the socket too.

  The type is opaque and its layout can change between Cordial versions. A
  session is not guaranteed to survive a hot upgrade of Cordial, so hold one
  for a short scope or reconnect after upgrading.

  A session holds the pair record it authenticated with and uses it for
  service TLS. Inspecting a session shows the device and omits credentials.
  """

  alias Cordial.{Device, Error}
  alias Cordial.Lockdown.Conn
  alias Cordial.Machine.Lockdown, as: Machine

  @typedoc false
  @type state :: %{link: Conn.link(), machine: Machine.t(), pair_record: term()}

  @opaque t :: %__MODULE__{link: Conn.link(), machine: Machine.t(), pair_record: term()}

  @enforce_keys [:link, :machine, :pair_record]
  defstruct [:link, :machine, :pair_record]

  @doc false
  @spec new(Conn.link(), Machine.t(), term()) :: t()
  def new(link, machine, pair_record) do
    %__MODULE__{link: link, machine: machine, pair_record: pair_record}
  end

  @doc false
  @spec fetch(term()) :: {:ok, state()} | :error
  def fetch(%__MODULE__{link: link, machine: machine, pair_record: pair_record}) do
    {:ok, %{link: link, machine: machine, pair_record: pair_record}}
  end

  def fetch(_other), do: :error

  @doc """
  Returns the device this session is authenticated with.
  """
  @spec device(t()) :: Device.t()
  def device(%__MODULE__{link: link}), do: link.device

  @doc """
  Transfers the session's socket to `pid`, which becomes the only process
  that may use the session.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{link: link}, pid) when is_pid(pid) do
    Conn.transfer(link, pid)
  end
end

defimpl Inspect, for: Cordial.Session do
  use Cordial.Boundary, classify_to: Cordial

  # The pair record includes the host private key.
  def inspect(session, _opts) do
    {:ok, %{link: link}} = Cordial.Session.fetch(session)
    "#Cordial.Session<#{Cordial.Lockdown.Conn.label(link)}>"
  end
end
