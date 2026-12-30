defmodule Cordial.Server do
  @moduledoc """
  Layer 2 OTP `GenServer` orchestration. Lynx `server_law` covers `Monitor`,
  `LockdownConn` and `Syslog`. ExUnit exercises `Cordial.Lockdown` setup,
  cancellation and delegation to the `LockdownConn` protocol callbacks.
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [
      Cordial.Error,
      Cordial.Device,
      Cordial.Wire,
      Cordial.Machine,
      Cordial.Transport,
      Cordial.Codec
    ],
    exports: :all
end
