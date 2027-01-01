defmodule Cordial.Application do
  @moduledoc false

  use Application

  alias Cordial.{Monitor, Options}

  @impl true
  def start(_type, _args) do
    monitor_children = monitor_children(Application.get_env(:cordial, :monitor, false))

    children =
      [
        {DynamicSupervisor, name: Cordial.Syslog.Supervisor, strategy: :one_for_one},
        {DynamicSupervisor, name: Cordial.RSD.Supervisor, strategy: :one_for_one}
      ] ++ monitor_children

    Supervisor.start_link(children, strategy: :one_for_one, name: Cordial.Supervisor)
  end

  @doc false
  def monitor_children(false), do: []
  def monitor_children(nil), do: []

  def monitor_children(true) do
    [{Monitor, name: Monitor, reconnect: [retry_initial?: true]}]
  end

  def monitor_children(opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      normalized =
        opts
        |> Options.validate!(:monitor)
        |> Keyword.put_new(:name, Monitor)
        |> default_application_reconnect()

      [{Monitor, normalized}]
    else
      raise ArgumentError, "invalid :monitor application configuration"
    end
  end

  def monitor_children(_invalid) do
    raise ArgumentError, "invalid :monitor application configuration"
  end

  defp default_application_reconnect(opts) do
    case Keyword.fetch(opts, :reconnect) do
      :error ->
        Keyword.put(opts, :reconnect, retry_initial?: true)

      {:ok, true} ->
        Keyword.put(opts, :reconnect, retry_initial?: true)

      {:ok, false} ->
        opts

      {:ok, reconnect_opts} when is_list(reconnect_opts) ->
        Keyword.put(opts, :reconnect, Keyword.put_new(reconnect_opts, :retry_initial?, true))
    end
  end
end
