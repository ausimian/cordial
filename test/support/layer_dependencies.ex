defmodule Cordial.Test.LayerDependencies do
  @moduledoc """
  Verifies Cordial's strictly acyclic one-way layer DAG on top of Elixir's
  `Boundary` compiler.

  `Boundary` enforces cross-layer references (including alias references),
  exports, unclassified modules, and boundary-level cycles at compile time
  (`mix compile --warnings-as-errors`). This module adds:

    1. Compact guardrails over declared boundaries (one-way layer ranks,
       top-level boundaries only, safety checks enabled, no `dirty_xrefs`,
       `Cordial.Transport` isolated to the behaviour module, and explicit
       `classify_to` on protocol implementations).
    2. Whole-program module-level cycle detection via `:digraph_utils` so
       intra-boundary module cycles—which `Boundary` allows by design, but
       Lynx forbids—fail the suite.
  """

  alias Boundary.Definition
  alias Boundary.Mix.{CompilerState, View}

  @app :cordial

  # Strict one-way layer order matching LYNX_PROOF_PLAN.md.
  @layer_ranks %{
    Cordial.Boundary => 0,
    Cordial.Error => 1,
    Cordial.Device => 1,
    Cordial.Wire => 2,
    Cordial.Machine => 3,
    Cordial.Transport => 4,
    Cordial.Codec => 4,
    Cordial.Server => 5,
    Cordial.Transport.PairRecord => 6,
    Cordial.Transport.SmolNet => 7,
    Cordial.Transport.Socket => 7,
    Cordial => 8,
    Cordial.Test => 9
  }

  @type violation ::
          {:empty_app_modules, atom()}
          | {:untraced_modules, [module()]}
          | {:boundary_error, Boundary.error()}
          | {:unranked_boundary, module()}
          | {:invalid_boundary_dep, module(), module(), String.t()}
          | {:nested_boundary, module(), [module()]}
          | {:disabled_boundary_check, module(), atom()}
          | {:dirty_xrefs_not_allowed, module(), [module()]}
          | {:unexpected_transport_submodule, module()}
          | {:unclassified_protocol_impl, module()}
          | {:module_cycle, [module()]}

  @doc """
  Loads the compiled `:cordial` boundary view, compiler-traced references, and
  app module list.
  """
  @spec load_state() ::
          {:ok, Boundary.view(), [Boundary.ref()], [module()]} | {:error, [violation()]}
  def load_state do
    Boundary.Mix.load_app()
    app_modules = Boundary.Mix.app_modules(@app) |> Enum.sort()

    with :ok <- check_non_empty_modules(app_modules),
         :ok <- ensure_compiler_state_loaded(),
         :ok <- verify_all_modules_traced(app_modules) do
      view = View.build()
      references = CompilerState.references()
      {:ok, view, references, app_modules}
    end
  end

  @doc """
  Checks the live compiled `:cordial` project against `Boundary.errors/2`,
  boundary guardrails, and module-level cycle freedom.
  """
  @spec check_architecture() :: :ok | {:error, [violation()]}
  def check_architecture do
    with {:ok, view, references, app_modules} <- load_state() do
      check_state(view, references, app_modules)
    end
  end

  @doc """
  Runs `Boundary.errors/2`, boundary guardrails, and module cycle detection
  against an explicit `view`, `references`, and `app_modules` list.
  """
  @spec check_state(Boundary.view(), [Boundary.ref()], [module()]) ::
          :ok | {:error, [violation()]}
  def check_state(view, references, app_modules) do
    boundary_errors =
      view
      |> Boundary.errors(references)
      |> Enum.map(&{:boundary_error, &1})

    guardrail_errors = verify_boundary_guardrails(view)

    cycle_errors =
      app_modules
      |> find_module_cycles(references)
      |> Enum.map(&{:module_cycle, &1})

    case boundary_errors ++ guardrail_errors ++ cycle_errors do
      [] -> :ok
      violations -> {:error, violations}
    end
  end

  @doc """
  Verifies that every declared boundary in `view` obeys the one-way layer
  ranking, is top-level, keeps safety checks enabled without `dirty_xrefs`,
  isolates `Cordial.Transport` to the behaviour module, and requires explicit
  `classify_to` on protocol implementations.
  """
  @spec verify_boundary_guardrails(Boundary.view()) :: [violation()]
  def verify_boundary_guardrails(view) do
    boundary_errors =
      view
      |> Boundary.all()
      |> Enum.sort_by(& &1.name)
      |> Enum.flat_map(&validate_boundary(view, &1))

    transport_submodule_errors =
      view.classifier.modules
      |> Enum.filter(fn {mod, boundary} ->
        boundary == Cordial.Transport and mod != Cordial.Transport
      end)
      |> Enum.map(fn {mod, _boundary} -> {:unexpected_transport_submodule, mod} end)
      |> Enum.sort()

    protocol_impl_errors =
      (view.protocol_impls || MapSet.new())
      |> Enum.filter(&(Definition.classified_to(&1, view.boundary_defs) == nil))
      |> Enum.sort()
      |> Enum.map(&{:unclassified_protocol_impl, &1})

    boundary_errors ++ transport_submodule_errors ++ protocol_impl_errors
  end

  @doc """
  Finds all strongly connected components of size > 1 in the module-level
  dependency graph built from `references` restricted to `modules`.
  """
  @spec find_module_cycles([module()], [Boundary.ref()]) :: [[module()]]
  def find_module_cycles(modules, references) do
    module_set = MapSet.new(modules)
    graph = :digraph.new([:cyclic])

    try do
      Enum.each(modules, &:digraph.add_vertex(graph, &1))

      Enum.each(references, fn %{from: from, to: to} ->
        if from != to and MapSet.member?(module_set, from) and MapSet.member?(module_set, to) do
          :digraph.add_edge(graph, from, to)
        end
      end)

      graph
      |> :digraph_utils.strong_components()
      |> Enum.filter(&(length(&1) > 1))
      |> Enum.map(&Enum.sort/1)
      |> Enum.sort()
    after
      :digraph.delete(graph)
    end
  end

  defp check_non_empty_modules([]), do: {:error, [{:empty_app_modules, @app}]}
  defp check_non_empty_modules(_modules), do: :ok

  defp ensure_compiler_state_loaded do
    if is_nil(CompilerState.boundary_defs(@app)) do
      {:ok, pid} = CompilerState.start_link()
      Process.unlink(pid)
    end

    :ok
  end

  defp verify_all_modules_traced(app_modules) do
    encountered =
      @app
      |> CompilerState.encountered_modules()
      |> MapSet.new()

    untraced = Enum.reject(app_modules, &MapSet.member?(encountered, &1))

    if untraced == [], do: :ok, else: {:error, [{:untraced_modules, untraced}]}
  end

  defp validate_boundary(view, boundary) do
    rank_errors =
      case Map.fetch(@layer_ranks, boundary.name) do
        {:ok, from_rank} -> validate_deps(view, boundary, from_rank)
        :error -> [{:unranked_boundary, boundary.name}]
      end

    nesting_errors =
      if boundary.ancestors == [],
        do: [],
        else: [{:nested_boundary, boundary.name, boundary.ancestors}]

    dirty_xref_errors =
      if Enum.empty?(boundary.dirty_xrefs),
        do: [],
        else: [{:dirty_xrefs_not_allowed, boundary.name, Enum.sort(boundary.dirty_xrefs)}]

    rank_errors ++ nesting_errors ++ validate_checks(boundary) ++ dirty_xref_errors
  end

  defp validate_deps(view, boundary, from_rank) do
    Enum.flat_map(boundary.deps, fn {dep, _mode} ->
      if Boundary.app(view, dep) == view.main_app do
        validate_dep_rank(boundary.name, from_rank, dep)
      else
        []
      end
    end)
  end

  defp validate_dep_rank(boundary_name, from_rank, dep) do
    case Map.fetch(@layer_ranks, dep) do
      {:ok, dep_rank} when dep_rank < from_rank ->
        []

      {:ok, dep_rank} ->
        [
          {:invalid_boundary_dep, boundary_name, dep,
           "expected dep rank (#{dep_rank}) < boundary rank (#{from_rank})"}
        ]

      :error ->
        [{:invalid_boundary_dep, boundary_name, dep, "dependency is not ranked"}]
    end
  end

  defp validate_checks(boundary) do
    []
    |> maybe_add(
      boundary.name != Cordial.Boundary and not boundary.check.in,
      {:disabled_boundary_check, boundary.name, :in}
    )
    |> maybe_add(not boundary.check.out, {:disabled_boundary_check, boundary.name, :out})
    |> maybe_add(not boundary.check.aliases, {:disabled_boundary_check, boundary.name, :aliases})
  end

  defp maybe_add(list, true, item), do: list ++ [item]
  defp maybe_add(list, false, _item), do: list
end
