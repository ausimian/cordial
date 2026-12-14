defmodule Cordial.MixProject do
  use Mix.Project

  def project do
    [
      app: :cordial,
      version: "0.1.0",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      consolidate_protocols: Mix.env() not in [:test, :laws],
      start_permanent: Mix.env() == :prod,
      deps: deps(),
      aliases: aliases()
    ]
  end

  def cli do
    [
      preferred_envs: [
        "test.laws": :laws,
        "laws.ide": :laws
      ]
    ]
  end

  def application do
    [
      extra_applications: [:logger, :ssl, :public_key],
      mod: {Cordial.Application, []}
    ]
  end

  defp elixirc_paths(env) when env in [:test, :laws], do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      {:pealist, "~> 0.3.0"},
      {:lynx, "~> 0.3.0", only: :laws}
    ]
  end

  defp aliases do
    [
      "test.laws": [&run_laws/1],
      "laws.ide": [&laws_ide/1]
    ]
  end

  defp run_laws(args) do
    Mix.Task.run("app.start")
    Application.ensure_all_started(:ex_unit)
    Code.require_file("laws/test_helper.exs")

    files =
      case args do
        [] -> Path.wildcard("laws/*_laws_test.exs") |> Enum.sort()
        paths -> paths
      end

    Enum.each(files, &Code.require_file/1)

    case ExUnit.run() do
      %{failures: 0} -> :ok
      %{failures: n} -> Mix.raise("#{n} Lynx law suite(s) failed")
    end
  end

  defp laws_ide(_args) do
    {_, 0} =
      System.cmd("mix", ["test.laws"],
        env: [{"MIX_ENV", "laws"}, {"LYNX_DEBUG", "olean"}],
        into: IO.stream(:stdio, :line)
      )

    for lakefile <- Path.wildcard("laws/postlude/*/lakefile.toml") |> Enum.sort() do
      path = Path.dirname(lakefile)
      IO.puts("Building Lake package #{path}...")
      {_, 0} = System.cmd("lake", ["build"], cd: path, into: IO.stream(:stdio, :line))
    end
  end
end
