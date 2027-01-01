defmodule Cordial.Test do
  @moduledoc false

  use Cordial.Boundary,
    top_level?: true,
    deps: [
      Cordial,
      Cordial.Error,
      Cordial.Device,
      Cordial.Wire,
      Cordial.Machine,
      Cordial.Transport,
      Cordial.Transport.PairRecord,
      Cordial.Transport.SmolNet,
      Cordial.Transport.Socket,
      Cordial.Codec,
      Cordial.Server
    ],
    exports: []
end
