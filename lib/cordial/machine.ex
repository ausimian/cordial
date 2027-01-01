defmodule Cordial.Machine do
  @moduledoc """
  Layer 1 pure Sans-I/O protocol state machines (`AFC`, `Backoff`,
  `DeviceRegistry`, `Lockdown`, `RemoteXPC`, and `Syslog`).
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Device, Cordial.Wire],
    exports: :all
end
