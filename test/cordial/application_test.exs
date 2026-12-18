defmodule Cordial.ApplicationTest do
  use ExUnit.Case, async: true

  # The release handler finds the processes running each module by walking
  # the supervision tree, so every worker Cordial starts must sit under a
  # supervisor it can reach.
  test "Cordial.Supervisor runs one DynamicSupervisor per worker type" do
    children = Supervisor.which_children(Cordial.Supervisor)

    for sup <- [Cordial.Lockdown.Supervisor, Cordial.Syslog.Supervisor] do
      assert {^sup, pid, :supervisor, [DynamicSupervisor]} = List.keyfind(children, sup, 0)
      assert pid == Process.whereis(sup)
    end

    assert length(children) == 2
  end
end
