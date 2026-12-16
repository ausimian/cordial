defmodule Cordial.Codec do
  @moduledoc """
  Behaviour for message codecs used by Cordial's Layer 2 `GenServer`s.

  Production implementations wrap `Cordial.Wire.MuxFrame` and
  `Cordial.Wire.LengthFrame` using `Pealist` for Apple Property List
  serialization. Verification and test harnesses can inject a lightweight tuple
  codec so Lynx `server_law` interleaving searches avoid XML/binary plist
  overhead on every step.

  Errors must be returned as structured `%Cordial.Error{}` values without eager
  string formatting or protocol dispatch so verified Layer 2 paths stay
  Lynx-compatible.
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Device, Cordial.Wire, Cordial.Machine],
    exports: :all

  alias Cordial.Error

  @typedoc """
  Decoded protocol message accepted by `c:encode/1` and returned by
  `c:decode/1`.
  """
  @type message :: term()

  @typedoc """
  Encoded frame representation returned by `c:encode/1` and accepted by
  `c:decode/1` (for example a framed wire binary in production codecs or a
  tagged tuple in test and Lynx codecs).
  """
  @type frame :: term()

  @doc """
  Encodes a protocol `message` into a framed wire representation.
  """
  @callback encode(message()) :: {:ok, frame()} | {:error, Error.t()}

  @doc """
  Decodes an encoded `frame` back into a protocol message.
  """
  @callback decode(frame()) :: {:ok, message()} | {:error, Error.t()}

  @doc """
  Decodes an encoded `frame` back into a protocol message using a custom
  `max_frame_size` limit in bytes.

  Optional callback implemented by codecs that enforce a wire frame size limit.
  Callers fall back to `c:decode/1` when not exported.
  """
  @callback decode(frame(), max_frame_size :: non_neg_integer()) ::
              {:ok, message()} | {:error, Error.t()}

  @optional_callbacks decode: 2
end
