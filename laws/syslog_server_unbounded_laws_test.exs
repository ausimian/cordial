defmodule Cordial.SyslogServerLawDirectTransport do
  @moduledoc false
  @behaviour Cordial.Transport

  use Lynx.Recorder

  @impl Cordial.Transport
  def connect(_endpoint, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def send(_sock, _frame, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def recv(_sock, _len, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def setopts(:direct_sock, active: :once), do: :ok
  def setopts(:direct_sock, _opts), do: {:error, :einval}
  def setopts(_sock, _opts), do: {:error, :closed}

  @impl Cordial.Transport
  def controlling_process(_sock, _pid), do: :ok

  @impl Cordial.Transport
  def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def close(_sock), do: :ok

  @impl Cordial.Transport
  def handle_msg({:direct_syslog, :data, chunk}, :direct_sock), do: {:data, chunk}
  def handle_msg({:direct_syslog, :closed}, :direct_sock), do: :closed
  def handle_msg({:direct_syslog, :error, reason}, :direct_sock), do: {:error, reason}
  def handle_msg(_msg, _sock), do: :ignore
end

defmodule Cordial.SyslogServerUnboundedClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.Syslog

  @impl Lynx.Client
  def init(%{syslog: syslog}, _arg), do: syslog

  @impl Lynx.Client
  def turn(syslog) do
    choices do
      :attach ->
        _res = Syslog.attach(syslog, :direct_sock, :infinity)
        {:ok, syslog}

      :active_once ->
        _res = Syslog.setopts(syslog, [active: :once], :infinity)
        {:ok, syslog}

      :active_two ->
        _res = Syslog.setopts(syslog, [active: 2], :infinity)
        {:ok, syslog}

      :active_zero ->
        _res = Syslog.setopts(syslog, [active: 0], :infinity)
        {:ok, syslog}

      :active_false ->
        _res = Syslog.setopts(syslog, [active: false], :infinity)
        {:ok, syslog}

      :active_true ->
        _res = Syslog.setopts(syslog, [active: true], :infinity)
        {:ok, syslog}

      :invalid_opt ->
        _res = Syslog.setopts(syslog, [active: -1], :infinity)
        {:ok, syslog}

      :chunk_single ->
        Kernel.send(syslog, {:direct_syslog, :data, <<"a", 0>>})
        {:ok, syslog}

      :chunk_multi ->
        Kernel.send(syslog, {:direct_syslog, :data, <<"a", 0, "b", 0>>})
        {:ok, syslog}

      :chunk_partial ->
        Kernel.send(syslog, {:direct_syslog, :data, <<"part">>})
        {:ok, syslog}

      :chunk_oversized ->
        Kernel.send(syslog, {:direct_syslog, :data, <<"1234567890", 0>>})
        {:ok, syslog}

      :chunk_prefix_oversized ->
        Kernel.send(syslog, {:direct_syslog, :data, <<"a", 0, "b", 0, "1234567890", 0>>})
        {:ok, syslog}

      :peer_closed ->
        Kernel.send(syslog, {:direct_syslog, :closed})
        {:ok, syslog}

      :peer_error ->
        Kernel.send(syslog, {:direct_syslog, :error, :econnreset})
        {:ok, syslog}

      :crash ->
        {:stop, :crashed, syslog}
    end
  end
end

defmodule Cordial.SyslogServerUnboundedLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    SyslogServerLawDirectTransport,
    SyslogServerUnboundedClient
  }

  alias Cordial.Server.Syslog

  @direct_syslog_opts [
    transport: SyslogServerLawDirectTransport,
    tag: :log,
    active: :once,
    max_frame_size: 8
  ]

  @doc false
  def valid_active?(true), do: true
  def valid_active?(false), do: true
  def valid_active?(:once), do: true
  def valid_active?(n) when is_integer(n) and n > 0, do: true
  def valid_active?(_), do: false

  @doc false
  def draining?({:draining, _err}), do: true
  def draining?(_other), do: false

  @doc false
  def syslog_invariant?(state) do
    m = state.machine

    valid_active?(m.active) and
      (m.phase != :closed or (state.socket == nil and not m.socket_armed? and m.queue == [])) and
      (not draining?(m.phase) or
         (state.socket == nil and not m.socket_armed? and m.active == false and m.queue != [])) and
      (state.socket != nil or not m.socket_armed?) and
      (not m.socket_armed? or (m.phase == :open and state.socket != nil and m.queue == []))
  end

  laws "Server.Syslog unbounded" do
    postlude "postlude/syslog_server_unbounded"
    termination_suffix &Cordial.Wire.Buffer.drain/4, ~LEAN"partial_fixpoint"

    dynamic &SyslogServerLawDirectTransport.setopts/2
    dynamic &SyslogServerLawDirectTransport.close/1
    dynamic &SyslogServerLawDirectTransport.handle_msg/2

    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.AFCFrame

    server_law syslog_server_unbounded_invariants,
      servers: [
        syslog: {Syslog, @direct_syslog_opts}
      ],
      clients: [
        actors: {SyslogServerUnboundedClient, nil}
      ],
      bound: :infinity,
      invariants: [syslog: syslog_invariant?(state)],
      proof: ~LEAN"""
      intro depth turns instances
      refine Lynx.Servers.invariably_of_receives_single _ _ _ _ _ _
        SyslogServerUnboundedProofs.ValidState SyslogServerUnboundedProofs.SyslogReceived
        (fun _ => SyslogServerUnboundedProofs.valid_state_implies_invariant _)
        (SyslogServerUnboundedProofs.syslog_keeps depth)
        (by
          have hcb : ∀ (f : Lynx.Term → Lynx.Result) (x : Lynx.Term),
              Lynx.Servers.GenServer.callback (some f) (· x) = f x := fun _ _ => rfl
          rw [hcb]
          exact SyslogServerUnboundedProofs.syslog_init depth)
        fun role inside _ => ?_
      simp only [List.mem_singleton] at inside
      subst inside
      exact ⟨fun _ found _ => by cases found; exact .ofExcept _,
        fun _ found _ => by cases found; exact SyslogServerUnboundedProofs.client_turn_publishes _ _⟩
      """
  end
end
