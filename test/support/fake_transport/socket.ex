defmodule Cordial.Test.FakeTransport.Socket do
  @moduledoc """
  Opaque handle returned by `Cordial.Test.FakeTransport.connect/2` and
  `Cordial.Test.FakeTransport.upgrade_tls/3`.
  """

  @type t :: %__MODULE__{
          endpoint: pid(),
          id: reference(),
          tls?: boolean()
        }

  defstruct [:endpoint, :id, tls?: false]
end
