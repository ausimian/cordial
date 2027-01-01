defmodule Cordial.Wire do
  @moduledoc """
  Layer 1 pure wire framing and buffering modules (`MuxFrame`, `LengthFrame`,
  `NullFrame`, `AFCFrame`, `CDTunnel`, `IPv6Frame`, and `Buffer`).
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Device],
    exports: :all
end
