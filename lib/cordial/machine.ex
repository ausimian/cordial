defmodule Cordial.Machine do
  @moduledoc """
  Layer 1 pure Sans-I/O protocol state machines (`DeviceRegistry`, `Connect`,
  `Lockdown`, and `Syslog`).
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Device, Cordial.Wire],
    exports: :all
end
