defmodule Cordial.Server do
  @moduledoc """
  Layer 2 OTP `GenServer` orchestration modules (`Monitor`, `LockdownConn`,
  and `Syslog`), verified via Lynx `server_law`.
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
