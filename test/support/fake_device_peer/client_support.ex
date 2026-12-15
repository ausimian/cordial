defmodule Cordial.Test.FakeDevicePeer.ClientSupport do
  @moduledoc false

  defmacro __using__(_opts) do
    if Code.ensure_loaded?(Lynx.Client) do
      quote do
        use Lynx.Client
        import Cordial.Test.FakeDevicePeer.ClientSupport, only: [impl_client: 0]
      end
    else
      quote do
        import Cordial.Test.FakeDevicePeer.ClientSupport, only: [choices: 1, impl_client: 0]
      end
    end
  end

  defmacro impl_client do
    if Code.ensure_loaded?(Lynx.Client) do
      quote do
        @impl Lynx.Client
      end
    end
  end

  defmacro choices(do: block) do
    clauses =
      for clause <- List.wrap(block) do
        case clause do
          {:->, _, [[{:when, _, [name, condition]}], body]} when is_atom(name) ->
            {name, condition, body}

          {:->, _, [[name], body]} when is_atom(name) ->
            {name, true, body}
        end
      end

    {entries, branches} =
      clauses
      |> Enum.with_index(fn {name, condition, body}, index ->
        entry = {:{}, [], [name, index, condition]}
        branch = hd(quote generated: true, do: (unquote(index) -> unquote(body)))
        {entry, branch}
      end)
      |> Enum.unzip()

    quote generated: true do
      case Cordial.Test.FakeDevicePeer.ClientSupport.__choices__(unquote(entries)) do
        unquote(branches)
      end
    end
  end

  def __choices__(clauses) when is_list(clauses) do
    available =
      for {name, index, condition} <- clauses, condition not in [false, nil], do: {name, index}

    elem(Enum.random(available), 1)
  end
end
