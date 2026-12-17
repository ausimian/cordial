defmodule Cordial.Codec do
  @moduledoc """
  Behaviour for message codecs used by Cordial's Layer 2 `GenServer`s.

  A codec owns both framing and serialization: `c:encode/1` turns a message
  into a frame to send, and `c:decode/2` feeds whatever the transport
  delivered (a TCP chunk in production) into the codec's own decode state and
  returns every message completed by it. The servers never see partial
  frames.

  Production implementations (`Cordial.Codec.Length`, `Cordial.Codec.Mux`)
  buffer bytes with `Cordial.Wire.Buffer` and decode payloads with `Pealist`.
  Verification and test harnesses can inject a lightweight tuple codec so Lynx
  `server_law` interleaving searches avoid plist overhead on every step.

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
  `c:decode/2`.
  """
  @type message :: term()

  @typedoc """
  Encoded frame representation returned by `c:encode/1` (for example a framed
  wire binary in production codecs or a tagged tuple in test codecs).
  """
  @type frame :: term()

  @typedoc """
  Data delivered by the transport and fed to `c:decode/2`. Production codecs
  accept arbitrary binary chunks that need not align with frame boundaries.
  """
  @type chunk :: term()

  @typedoc "Codec-owned decode state created by `c:new/1`."
  @type state :: term()

  @doc """
  Creates an empty decode state that rejects frames larger than
  `max_frame_size` bytes.
  """
  @callback new(max_frame_size :: non_neg_integer()) :: state()

  @doc """
  Encodes a protocol `message` into a frame to send.
  """
  @callback encode(message()) :: {:ok, frame()} | {:error, Error.t()}

  @doc """
  Feeds `chunk` into `state` and returns every message it completes, in
  arrival order.

  Returns `{:error, messages, error}` when the stream is malformed; `messages`
  holds those decoded before the error, and the stream cannot be resumed.
  """
  @callback decode(state(), chunk()) ::
              {:ok, [message()], state()} | {:error, [message()], Error.t()}

  @doc """
  Returns `true` when `state` holds bytes of an incomplete frame.
  """
  @callback buffered?(state()) :: boolean()
end
