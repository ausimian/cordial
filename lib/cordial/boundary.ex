defmodule Cordial.Boundary do
  @moduledoc false

  # `boundary` is only enabled for Cordial's own `:test` and `:laws` builds
  # (never `:dev`, `:prod`, or downstream consumers—even if a consumer app
  # already has `boundary` loaded on its code path).
  if Code.ensure_loaded?(Boundary) and
       Code.ensure_loaded?(Mix.Project) and
       Process.whereis(Mix.ProjectStack) != nil and
       :boundary in Keyword.get(Mix.Project.config(), :compilers, []) do
    Code.eval_quoted(
      quote(do: use(Boundary, top_level?: true, deps: [], check: [in: false, aliases: true])),
      [],
      __ENV__
    )
  end

  defmacro __using__(opts) do
    if enabled?() do
      quote do
        use Boundary, unquote(opts)
      end
    end
  end

  defp enabled? do
    Code.ensure_loaded?(Boundary) and
      Code.ensure_loaded?(Mix.Project) and
      Process.whereis(Mix.ProjectStack) != nil and
      :boundary in Keyword.get(Mix.Project.config(), :compilers, [])
  end
end
