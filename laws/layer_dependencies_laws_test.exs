defmodule Cordial.LayerDependenciesLawsTest do
  use ExUnit.Case, async: true

  alias Cordial.Test.LayerDependencies

  @external_resource Boundary.Mix.manifest_path("boundary_references")
  @external_resource Boundary.Mix.manifest_path("boundary_modules")
  @external_resource Path.join(Mix.Project.manifest_path(), "compile.elixir")

  @moduledoc """
  Enforces Cordial's strictly acyclic one-way layer DAG against the `MIX_ENV=laws`
  build so Lynx-enabled conditional expansions (such as `FakeDevicePeer`'s
  `Lynx.Client` integration) are checked alongside the `:test` build.
  """

  describe "live :cordial architecture (laws build)" do
    test "passes Boundary checks, strict one-way layer ranks, and intra-boundary cycle checks" do
      assert :ok == LayerDependencies.check_architecture()
    end
  end
end
