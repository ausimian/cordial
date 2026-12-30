defmodule Cordial.Transport do
  @moduledoc """
  Behaviour for connection-oriented transports used by Cordial's Layer 2
  `GenServer`s and Layer 3 `Cordial.Channel`.

  Implementations normalize socket operations and process mailbox messages
  across `:gen_tcp`, `:ssl`, and in-memory test/Lynx fakes so callers never
  branch on the underlying transport type.

  Error reasons must remain structured terms (such as POSIX/`:ssl` error atoms,
  tagged tuples, or `%Cordial.Error{}`) without eager string formatting or
  protocol dispatch so verified Layer 2 paths stay Lynx-compatible.

  `c:connect/2`, `c:send/3`, `c:recv/3`, and `c:upgrade_tls/3` take a
  `t:timeout/0` budget, which callers derive from their own deadlines (Layer 3
  passes the time remaining on the caller's `:timeout`). Implementations should
  return within that budget, failing with `{:error, :timeout}` when it runs
  out. A transport that cannot bound an operation may ignore the budget, but
  then nothing else can interrupt that call.

  The optional `c:close/2` callback takes the remaining budget for shutdown.
  Even when the budget has expired, the transport must close the socket.
  """

  # Covers only the `Cordial.Transport` behaviour seam (Layer 1/2).
  # Concrete Layer 3 I/O adapters (`Cordial.Transport.PairRecord`,
  # `Cordial.Transport.Socket`) must declare their own `top_level?: true`
  # Layer 3 boundaries so they remain outside this lower behaviour boundary.
  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Device, Cordial.Wire, Cordial.Machine],
    exports: []

  @typedoc """
  Opaque transport handle returned by `c:connect/2` and `c:upgrade_tls/3`.
  """
  @type socket :: term()

  @typedoc """
  Connection target passed to `c:connect/2` (for example `{:local, path}`,
  `{:tcp, host, port}`, or a test/fake peer handle).
  """
  @type endpoint :: term()

  @typedoc """
  Opaque TLS credentials passed to `c:upgrade_tls/3` (such as a `usbmuxd` pair
  record or prepared `:ssl` options). Kept opaque in Layer 2 so verified
  servers never parse key material.
  """
  @type credentials :: term()

  @typedoc """
  Structured error reason returned on transport failure (for example a POSIX
  or `:ssl` reason term, or `%Cordial.Error{}`).
  """
  @type reason :: term()

  @typedoc """
  Normalized mailbox event produced by `c:handle_msg/2`.
  """
  @type event ::
          {:data, binary()}
          | :closed
          | {:error, reason()}
          | :ignore

  @doc """
  Opens a transport connection to `endpoint` within `timeout`.

  `Cordial.Lockdown` and the stateless `usbmuxd` requests call this in the
  caller's process, which then owns the socket.

  Newly connected sockets must start in passive binary mode (`active: false`)
  so callers control when to call `c:recv/3`, transfer ownership with
  `c:controlling_process/2`, or arm active delivery with `c:setopts/2`.
  """
  @callback connect(endpoint(), timeout()) :: {:ok, socket()} | {:error, reason()}

  @doc """
  Sends `payload` over `socket` within `timeout`.
  """
  @callback send(socket(), payload :: iodata(), timeout()) :: :ok | {:error, reason()}

  @doc """
  Receives `length` bytes from a passive-mode `socket` within `timeout`.

  When `length` is `0`, returns all currently available bytes. When `length > 0`,
  implementations must return `{:ok, binary}` with `byte_size(binary) == length`
  or `{:error, reason}` (never a truncated `{:ok, short_binary}` if the peer
  closes mid-read).

  A `length` of `0` with a `timeout` of `0` must return immediately: the
  buffered bytes if there are any, a timeout error if there are none, or the
  close or error that ended the connection. `Cordial.Lockdown` uses this to
  check a connection before each request.
  """
  @callback recv(socket(), length :: non_neg_integer(), timeout()) ::
              {:ok, binary()} | {:error, reason()}

  @doc """
  Applies transport options (such as `active: false`, `active: :once`, or
  `active: true`) to `socket`.

  Integer `:active` credit flow control is managed at higher layers (such as
  `Cordial.Machine.Syslog`) on top of `active: :once`, rather than via
  transport-level `:tcp_passive` / `:ssl_passive` notifications.
  """
  @callback setopts(socket(), opts :: keyword()) :: :ok | {:error, reason()}

  @doc """
  Transfers ownership of `socket` (and delivery of active-mode messages) to `pid`.
  """
  @callback controlling_process(socket(), pid()) :: :ok | {:error, reason()}

  @doc """
  Upgrades an existing plaintext `socket` to TLS using opaque `credentials`
  within `timeout`, returning the upgraded socket handle.
  """
  @callback upgrade_tls(socket(), credentials(), timeout()) ::
              {:ok, socket()} | {:error, reason()}

  @doc """
  Closes `socket`. Implementations should treat closing an already-closed
  socket as idempotent and return `:ok`.
  """
  @callback close(socket()) :: :ok

  @doc """
  Closes the socket with at most `timeout` milliseconds to wait for the peer.
  A zero budget still closes the socket. Transports without this callback
  use `c:close/1`.
  """
  @callback close(socket(), timeout()) :: :ok
  @optional_callbacks close: 2

  @doc false
  @spec default_close_timeout() :: non_neg_integer()
  def default_close_timeout, do: 50

  @doc false
  @spec close(module(), socket(), timeout()) :: :ok
  def close(transport, socket, timeout) do
    if function_exported?(transport, :close, 2) do
      transport.close(socket, timeout)
    else
      transport.close(socket)
    end
  end

  @doc """
  Classifies an incoming process mailbox `msg` for `socket` into a normalized
  transport `t:event/0`.

  Messages belonging to other sockets or unrelated senders must return
  `:ignore`.
  """
  @callback handle_msg(msg :: term(), socket()) :: event()
end
