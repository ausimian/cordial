defmodule Cordial.Application do
  @moduledoc false

  use Application

  @impl true
  def start(_type, _args) do
    # One `DynamicSupervisor` per worker type, each started only by the
    # module whose workers it runs.
    children = [
      Supervisor.child_spec(
        {DynamicSupervisor, name: Cordial.Lockdown.Supervisor, strategy: :one_for_one},
        id: Cordial.Lockdown.Supervisor
      ),
      Supervisor.child_spec(
        {DynamicSupervisor, name: Cordial.Syslog.Supervisor, strategy: :one_for_one},
        id: Cordial.Syslog.Supervisor
      )
    ]

    Supervisor.start_link(children, strategy: :one_for_one, name: Cordial.Supervisor)
  end
end
