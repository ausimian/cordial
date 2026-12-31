defmodule Cordial.AFC.File do
  @moduledoc """
  An opaque read-only remote file handle yielded to the callback of
  `Cordial.AFC.with_file/4`.

  Use `Cordial.AFC.read_chunk/3` to read chunks from the handle inside the
  callback. When `with_file/4` exits (normally or via `raise`, `throw`, or
  `exit`), the handle is marked closed locally and a best-effort
  `OP_FILE_CLOSE` is sent to the device. Any escaped reference to a
  `Cordial.AFC.File` returns `{:error, %Cordial.Error{reason: :closed}}` on
  subsequent reads.
  """

  @typedoc false
  @type state :: %{
          afc: term(),
          handle: non_neg_integer(),
          mode: :read,
          closed: :atomics.atomics_ref()
        }

  @opaque t :: %__MODULE__{
            afc: term(),
            handle: non_neg_integer(),
            mode: :read,
            closed: :atomics.atomics_ref()
          }

  @enforce_keys [:afc, :handle, :mode, :closed]
  defstruct [:afc, :handle, :mode, :closed]

  @doc false
  @spec new(term(), non_neg_integer(), :read) :: t()
  def new(afc, handle, mode \\ :read)
      when is_integer(handle) and handle >= 0 and mode == :read do
    %__MODULE__{
      afc: afc,
      handle: handle,
      mode: mode,
      closed: :atomics.new(1, signed: false)
    }
  end

  @doc false
  @spec fetch(term()) :: {:ok, state()} | :error
  def fetch(%__MODULE__{afc: afc, handle: handle, mode: mode, closed: closed}) do
    {:ok, %{afc: afc, handle: handle, mode: mode, closed: closed}}
  end

  def fetch(_other), do: :error

  @doc false
  @spec closed?(t()) :: boolean()
  def closed?(%__MODULE__{closed: closed}) do
    :atomics.get(closed, 1) == 1
  end

  @doc false
  @spec mark_closed(t()) :: :ok
  def mark_closed(%__MODULE__{closed: closed}) do
    :atomics.put(closed, 1, 1)
  end
end

defimpl Inspect, for: Cordial.AFC.File do
  use Cordial.Boundary, classify_to: Cordial

  def inspect(file, _opts) do
    {:ok, %{handle: handle, mode: mode}} = Cordial.AFC.File.fetch(file)
    suffix = if Cordial.AFC.File.closed?(file), do: ", closed", else: ""
    "#Cordial.AFC.File<handle: #{handle}, mode: #{inspect(mode)}#{suffix}>"
  end
end
