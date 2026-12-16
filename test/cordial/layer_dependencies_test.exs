defmodule Cordial.LayerDependenciesTest do
  use ExUnit.Case, async: true

  alias Cordial.Test.LayerDependencies

  @external_resource Boundary.Mix.manifest_path("boundary_references")
  @external_resource Boundary.Mix.manifest_path("boundary_modules")
  @external_resource Path.join(Mix.Project.manifest_path(), "compile.elixir")

  describe "live :cordial architecture" do
    test "passes Boundary, guardrail, and intra-boundary cycle checks" do
      assert :ok == LayerDependencies.check_architecture()
    end

    test "classifies every compiled module into its expected layer boundary" do
      assert {:ok, view, references, app_modules} = LayerDependencies.load_state()
      assert MapSet.size(Boundary.unclassified_modules(view)) == 0

      declared =
        view
        |> Boundary.all()
        |> Enum.map(& &1.name)
        |> MapSet.new()

      required_boundaries =
        MapSet.new([
          Cordial,
          Cordial.Boundary,
          Cordial.Error,
          Cordial.Device,
          Cordial.Wire,
          Cordial.Machine,
          Cordial.Transport,
          Cordial.Transport.PairRecord,
          Cordial.Transport.Socket,
          Cordial.Codec,
          Cordial.Server,
          Cordial.Test
        ])

      assert MapSet.subset?(required_boundaries, declared)

      assert Boundary.for_module(view, Cordial.Error).name == Cordial.Error
      assert Boundary.for_module(view, Cordial.Device).name == Cordial.Device
      assert Boundary.for_module(view, Cordial.Wire.Buffer).name == Cordial.Wire
      assert Boundary.for_module(view, Cordial.Machine.Lockdown).name == Cordial.Machine
      assert Boundary.for_module(view, Cordial.Transport).name == Cordial.Transport

      assert Boundary.for_module(view, Cordial.Transport.PairRecord).name ==
               Cordial.Transport.PairRecord

      assert Boundary.for_module(view, Cordial.Transport.Socket).name == Cordial.Transport.Socket
      assert Boundary.for_module(view, Cordial.Codec.Length).name == Cordial.Codec
      assert Boundary.for_module(view, Cordial.Server).name == Cordial.Server
      assert Boundary.for_module(view, Cordial.Application).name == Cordial
      assert Boundary.for_module(view, Cordial.Test.FakeTransport).name == Cordial.Test

      assert Enum.any?(
               references,
               &(&1.from == Cordial.Codec.Length and &1.to == Cordial.Wire.LengthFrame)
             )

      assert Enum.any?(
               references,
               &(&1.from == Cordial.Machine.Lockdown and &1.to == Cordial.Error)
             )

      for module <- app_modules do
        assert Boundary.for_module(view, module) != nil,
               "expected #{inspect(module)} to belong to a declared boundary"
      end
    end
  end

  describe "Boundary enforcement" do
    setup do
      assert {:ok, view, references, app_modules} = LayerDependencies.load_state()
      %{view: view, references: references, app_modules: app_modules}
    end

    test "rejects upward calls, plain alias references, and production-to-test references", %{
      view: view,
      references: references,
      app_modules: app_modules
    } do
      for {from, to, type, from_b, to_b} <- [
            {Cordial.Wire.Buffer, Cordial.Machine.Lockdown, :call, Cordial.Wire, Cordial.Machine},
            {Cordial.Error, Cordial.Application, :alias_reference, Cordial.Error, Cordial},
            {Cordial.Server, Cordial.Application, :call, Cordial.Server, Cordial},
            {Cordial.Application, Cordial.Test.FakeTransport, :call, Cordial, Cordial.Test},
            {Cordial.Codec.Mux, Cordial.Transport, :call, Cordial.Codec, Cordial.Transport}
          ] do
        ref = synthetic_ref(from, to, type)

        assert {:error, violations} =
                 LayerDependencies.check_state(view, [ref | references], app_modules)

        assert Enum.any?(violations, fn
                 {:boundary_error,
                  {:invalid_reference,
                   %{
                     from_boundary: ^from_b,
                     to_boundary: ^to_b,
                     reference: %{from: ^from, to: ^to}
                   }}} ->
                   true

                 _ ->
                   false
               end)
      end
    end

    test "catches intra-boundary module cycles that Boundary permits", %{
      view: view,
      references: references,
      app_modules: app_modules
    } do
      cycle_refs = [
        synthetic_ref(Cordial.Wire.Buffer, Cordial.Wire.MuxFrame, :call),
        synthetic_ref(Cordial.Wire.MuxFrame, Cordial.Wire.Buffer, :call)
      ]

      assert [] == Boundary.errors(view, cycle_refs ++ references)

      assert {:error, violations} =
               LayerDependencies.check_state(view, cycle_refs ++ references, app_modules)

      assert {:module_cycle, [Cordial.Wire.Buffer, Cordial.Wire.MuxFrame]} in violations
    end
  end

  describe "verify_boundary_guardrails/1" do
    setup do
      assert {:ok, view, _references, _app_modules} = LayerDependencies.load_state()
      %{view: view}
    end

    test "rejects lateral/upward deps, disabled checks, dirty_xrefs, nested and unranked boundaries",
         %{view: view} do
      nested =
        view.classifier.boundaries[Cordial.Wire]
        |> Map.put(:name, Cordial.Nested)
        |> Map.put(:ancestors, [Cordial])

      mutated =
        view
        |> update_in(
          [:classifier, :boundaries, Cordial.Device, :deps],
          &[{Cordial.Error, :runtime} | &1]
        )
        |> put_in([:classifier, :boundaries, Cordial.Wire, :check, :aliases], false)
        |> put_in([:classifier, :boundaries, Cordial.Machine, :check, :out], false)
        |> put_in([:classifier, :boundaries, Cordial.Test, :check, :in], false)
        |> put_in(
          [:classifier, :boundaries, Cordial.Codec, :dirty_xrefs],
          MapSet.new([Cordial.Application])
        )
        |> put_in([:classifier, :boundaries, Cordial.Nested], nested)
        |> Map.update!(:protocol_impls, &MapSet.put(&1, Inspect.Cordial.Wire.Buffer))

      violations = LayerDependencies.verify_boundary_guardrails(mutated)

      assert Enum.any?(
               violations,
               &match?({:invalid_boundary_dep, Cordial.Device, Cordial.Error, _}, &1)
             )

      assert {:disabled_boundary_check, Cordial.Wire, :aliases} in violations
      assert {:disabled_boundary_check, Cordial.Machine, :out} in violations
      assert {:disabled_boundary_check, Cordial.Test, :in} in violations
      assert {:dirty_xrefs_not_allowed, Cordial.Codec, [Cordial.Application]} in violations
      assert {:unranked_boundary, Cordial.Nested} in violations
      assert {:nested_boundary, Cordial.Nested, [Cordial]} in violations
      assert {:unclassified_protocol_impl, Inspect.Cordial.Wire.Buffer} in violations
    end

    test "isolates Cordial.Transport to the behaviour module and allows Layer 3 adapter boundaries",
         %{view: view} do
      misplaced =
        view
        |> put_in([:classifier, :modules, Cordial.Transport.Socket], Cordial.Transport)
        |> put_in([:module_to_app, Cordial.Transport.Socket], view.main_app)

      assert [{:unexpected_transport_submodule, Cordial.Transport.Socket}] ==
               LayerDependencies.verify_boundary_guardrails(misplaced)

      socket_boundary =
        view.classifier.boundaries[Cordial.Transport]
        |> Map.merge(%{
          name: Cordial.Transport.Socket,
          ancestors: [],
          deps: [{Cordial.Error, :runtime}, {Cordial.Transport, :runtime}],
          exports: [{Cordial.Transport.Socket, []}]
        })

      view_with_socket =
        view
        |> put_in([:classifier, :boundaries, Cordial.Transport.Socket], socket_boundary)
        |> update_in(
          [:classifier, :boundaries, Cordial, :deps],
          &[{Cordial.Transport.Socket, :runtime} | &1]
        )
        |> put_in([:classifier, :modules, Cordial.Transport.Socket], Cordial.Transport.Socket)
        |> put_in([:module_to_app, Cordial.Transport.Socket], view.main_app)

      assert [] == LayerDependencies.verify_boundary_guardrails(view_with_socket)

      assert [] ==
               Boundary.errors(view_with_socket, [
                 synthetic_ref(Cordial.Application, Cordial.Transport.Socket, :call)
               ])

      assert [
               {:invalid_reference,
                %{from_boundary: Cordial.Transport, to_boundary: Cordial.Transport.Socket}}
             ] =
               Boundary.errors(view_with_socket, [
                 synthetic_ref(Cordial.Transport, Cordial.Transport.Socket, :call)
               ])
    end
  end

  describe "find_module_cycles/2" do
    test "detects 2-node and 3-node cycles while allowing self-loops and acyclic diamonds" do
      diamond = [
        synthetic_ref(A, B, :call),
        synthetic_ref(A, C, :call),
        synthetic_ref(B, D, :call),
        synthetic_ref(C, D, :call),
        synthetic_ref(D, D, :call)
      ]

      assert [] == LayerDependencies.find_module_cycles([A, B, C, D], diamond)

      cycle = [
        synthetic_ref(A, B, :call),
        synthetic_ref(B, C, :call),
        synthetic_ref(C, A, :call)
      ]

      assert [[A, B, C]] == LayerDependencies.find_module_cycles([A, B, C], cycle)
    end
  end

  defp synthetic_ref(from, to, type) do
    %{
      from: from,
      to: to,
      from_function: {:synthetic, 0},
      type: type,
      mode: :runtime,
      file: "synthetic.ex",
      line: 1
    }
  end
end
