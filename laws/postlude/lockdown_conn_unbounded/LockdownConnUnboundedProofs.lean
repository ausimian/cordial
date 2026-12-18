module

public import Lynx
public import Lynx.Servers.Unbounded
public import Erlang.program
public import Elixir.Cordial.Machine.Lockdown
public import Elixir.Cordial.Server.LockdownConn
public import Elixir.Cordial.LockdownConnLawDirectTransport
public import Elixir.Cordial.LockdownConnUnboundedClient
public import Elixir.Cordial.LockdownConnUnboundedLawsTest

@[expose] public section

/-!
Inductive, Lean-kernel-verified proof that `Cordial.Server.LockdownConn`
preserves its core invariants for ANY number of clients, ANY number of turns,
and ANY call depth (`bound: :infinity`) via `Lynx.Servers.invariably_of_receives`.
-/

namespace LockdownConnUnboundedProofs

open Lynx Lynx.Concurrent Lynx.Servers

-- ---------------------------------------------------------------------------
-- 1. Pure machine & server invariants
-- ---------------------------------------------------------------------------

/-- Every entry in `Machine.Lockdown.queue` is a `{from, req}` pair. -/
def ValidQueue : Term → Prop
  | .nil => True
  | .cons (.tuple ⟨[_, _]⟩) rest => ValidQueue rest
  | _ => False

/-- `Machine.Lockdown.pending` is either `nil` or a `{from, req}` pair. -/
def ValidPending : Term → Prop
  | .atom "nil" => True
  | .tuple ⟨[_, _]⟩ => True
  | _ => False

/-- Field-level inductive invariant on `%Cordial.Machine.Lockdown{}`. -/
structure ValidMachineAt (entries : List (Term × Term)) (phase sid ssl pend q : Term) : Prop where
  h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Machine.Lockdown")
  h_phase : Term.mapLookup entries (.atom "phase") = some phase
  h_sid : Term.mapLookup entries (.atom "session_id") = some sid
  h_ssl : Term.mapLookup entries (.atom "ssl_enabled?") = some ssl
  h_pend : Term.mapLookup entries (.atom "pending") = some pend
  h_q : Term.mapLookup entries (.atom "queue") = some q
  session_has_id : phase = .atom "session_active" → sid ≠ .atom "nil"
  upgrading_invariants :
    phase = .atom "upgrading_tls" →
      sid ≠ .atom "nil" ∧ ∃ from_, pend = .tuple #[from_, .atom "upgrading_tls"]
  closed_idle : phase = .atom "closed" → pend = .atom "nil" ∧ q = .nil
  idle_empty_queue : pend = .atom "nil" → q = .nil
  valid_pend : ValidPending pend
  valid_q : ValidQueue q

/-- Inductive invariant on `%Cordial.Machine.Lockdown{}`. -/
def ValidMachine (m : Term) : Prop :=
  ∃ entries phase sid ssl pend q,
    m = .map entries ∧ ValidMachineAt entries phase sid ssl pend q

/-- Actions emitted by `Machine.Lockdown.step/2`. -/
def ValidAction (mPhase : Term) : Term → Prop
  | .tuple ⟨[.atom "reply", _, _]⟩ => True
  | .tuple ⟨[.atom "send", _]⟩ => mPhase ≠ .atom "upgrading_tls"
  | .tuple ⟨[.atom "upgrade_tls", _]⟩ => mPhase = .atom "upgrading_tls"
  | .atom "close" => mPhase = .atom "closed"
  | _ => False

/-- List of valid actions. -/
def ValidActions (mPhase : Term) : Term → Prop
  | .nil => True
  | .cons a rest => ValidAction mPhase a ∧ ValidActions mPhase rest
  | _ => False

/-- Actions that are purely `{:reply, _, _}`. -/
def OnlyReplies : Term → Prop
  | .nil => True
  | .cons (.tuple ⟨[.atom "reply", _, _]⟩) rest => OnlyReplies rest
  | _ => False

/-- Direct transport socket is `:plain_sock`, `:tls_sock`, or `nil`. -/
def ValidSocket (sock : Term) : Prop :=
  sock = .atom "nil" ∨ sock = .atom "plain_sock" ∨ sock = .atom "tls_sock"

/-- `TupleCodec` decode state is always `nil`. -/
def ValidCodecState (cs : Term) : Prop :=
  cs = .atom "nil"

/-- Timer list entries are `{from, timer_ref}` pairs. -/
def ValidTimers : Term → Prop
  | .nil => True
  | .cons (.tuple ⟨[_, _]⟩) rest => ValidTimers rest
  | _ => False

/-- Field-level inductive invariant on `%Cordial.Server.LockdownConn{}`. -/
structure ValidStateAt (entries : List (Term × Term)) (sock buf mach timers : Term) : Prop where
  h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.LockdownConn")
  h_transport :
    Term.mapLookup entries (.atom "transport") =
      some (.atom "Elixir.Cordial.LockdownConnLawDirectTransport")
  h_codec :
    Term.mapLookup entries (.atom "codec") = some (.atom "Elixir.Cordial.Test.TupleCodec")
  h_sock : Term.mapLookup entries (.atom "socket") = some sock
  h_cstate : Term.mapLookup entries (.atom "codec_state") = some buf
  h_mach : Term.mapLookup entries (.atom "machine") = some mach
  h_timers : Term.mapLookup entries (.atom "timers") = some timers
  /-- The opaque `meta` field is present (its value is unconstrained). -/
  h_meta : ∃ m, Term.mapLookup entries (.atom "meta") = some m
  /-- The law starts the conn without an `:opener`, so nothing is monitored. -/
  h_opener_mon : Term.mapLookup entries (.atom "opener_mon") = some (.atom "nil")
  /-- The law starts the conn without an `:owner`, so nothing is monitored. -/
  h_owner_mon : Term.mapLookup entries (.atom "owner_mon") = some (.atom "nil")
  valid_sock : ValidSocket sock
  valid_cstate : ValidCodecState buf
  valid_mach : ValidMachine mach
  valid_timers : ValidTimers timers

/-- Inductive invariant on `%Cordial.Server.LockdownConn{}`. -/
def ValidState (s : Term) : Prop :=
  ∃ entries sock buf mach timers, s = .map entries ∧ ValidStateAt entries sock buf mach timers

/-- Message predicate for `invariably_of_receives`: any `:direct_transport` data
message carries a `{:tuple_frame, payload}` tuple (non-binary). All 2-tuple
GenServer replies and 3-tuple `$gen_call` messages satisfy this trivially. -/
def LockdownReceived (msg : Term) : Prop :=
  ∀ frame, msg = .tuple #[.atom "direct_transport", .atom "data", frame] →
    ∃ payload, frame = .tuple #[.atom "tuple_frame", payload]

/-- Allowed specification for the single `LockdownConn` server. -/
abbrev connAllowed : Allowed := serversAllowed [ValidState] [LockdownReceived]

-- ---------------------------------------------------------------------------
-- 2. Map lookup / update helper lemmas
-- ---------------------------------------------------------------------------

private theorem mapLookup_getMapKeys {entries : List (Term × Term)} {k v : Term}
    (h : Term.mapLookup entries k = some v) :
    Term.getMapKeys [k] (.map entries) = [v] := by
  rw [Term.getMapKeys_single, h]; rfl

private theorem update_of_lookup {entries : List (Term × Term)} {k v newV : Term}
    (h : Term.mapLookup entries k = some v) :
    Erlang.maps.«update/3» k newV (.map entries) = .ok (.map (Term.mapPut k newV entries)) :=
  Erlang.maps.update_of_getMapKeys (mapLookup_getMapKeys h)

private theorem mapLookup_put_same (a : String) (v : Term) (entries : List (Term × Term)) :
    Term.mapLookup (Term.mapPut (.atom a) v entries) (.atom a) = some v := by
  rw [Term.mapLookup_mapPut]; simp

private theorem ValidMachineAt.toValid {entries phase sid ssl pend q}
    (hm : ValidMachineAt entries phase sid ssl pend q) : ValidMachine (.map entries) :=
  ⟨entries, phase, sid, ssl, pend, q, rfl, hm⟩

private theorem ValidMachineAt.phase_ne_upgrading_of_pend_nil {entries phase sid ssl q}
    (hm : ValidMachineAt entries phase sid ssl (.atom "nil") q) :
    phase ≠ .atom "upgrading_tls" := by
  intro hp
  obtain ⟨_, from_, hpend⟩ := hm.upgrading_invariants hp
  cases hpend

private theorem ValidMachineAt.update_pending {entries phase sid ssl pend q from_ req}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hnotUp : phase ≠ .atom "upgrading_tls")
    (hnotClosed : phase ≠ .atom "closed") :
    ValidMachineAt (Term.mapPut (.atom "pending") (.tuple #[from_, req]) entries)
      phase sid ssl (.tuple #[from_, req]) q where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
  h_sid := by simp [Term.mapLookup_mapPut, hm.h_sid]
  h_ssl := by simp [Term.mapLookup_mapPut, hm.h_ssl]
  h_pend := mapLookup_put_same "pending" _ _
  h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
  session_has_id := hm.session_has_id
  upgrading_invariants := fun hp => absurd hp hnotUp
  closed_idle := fun hp => absurd hp hnotClosed
  idle_empty_queue := fun h => by simp at h
  valid_pend := trivial
  valid_q := hm.valid_q

private theorem ValidMachineAt.update_queue {entries phase sid ssl pend q q'}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hne : pend ≠ .atom "nil" ∨ q' = .nil)
    (hclosed : phase = .atom "closed" → pend = .atom "nil" ∧ q' = .nil)
    (hq' : ValidQueue q') :
    ValidMachineAt (Term.mapPut (.atom "queue") q' entries)
      phase sid ssl pend q' where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
  h_sid := by simp [Term.mapLookup_mapPut, hm.h_sid]
  h_ssl := by simp [Term.mapLookup_mapPut, hm.h_ssl]
  h_pend := by simp [Term.mapLookup_mapPut, hm.h_pend]
  h_q := mapLookup_put_same "queue" _ _
  session_has_id := hm.session_has_id
  upgrading_invariants := hm.upgrading_invariants
  closed_idle := hclosed
  idle_empty_queue := fun hp => hne.elim (fun h => absurd hp h) id
  valid_pend := hm.valid_pend
  valid_q := hq'

private theorem ValidMachineAt.update_phase_pending {entries phase sid ssl pend q phase' from_ req}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hns : phase' ≠ .atom "session_active")
    (hnu : phase' ≠ .atom "upgrading_tls")
    (hnc : phase' ≠ .atom "closed") :
    ValidMachineAt
      (Term.mapPut (.atom "pending") (.tuple #[from_, req]) (Term.mapPut (.atom "phase") phase' entries))
      phase' sid ssl (.tuple #[from_, req]) q where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut]
  h_sid := by simp [Term.mapLookup_mapPut, hm.h_sid]
  h_ssl := by simp [Term.mapLookup_mapPut, hm.h_ssl]
  h_pend := mapLookup_put_same "pending" _ _
  h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
  session_has_id := fun hp => absurd hp hns
  upgrading_invariants := fun hp => absurd hp hnu
  closed_idle := fun hp => absurd hp hnc
  idle_empty_queue := fun h => by simp at h
  valid_pend := trivial
  valid_q := hm.valid_q

private theorem ValidMachineAt.clear_pending_queue {entries phase sid ssl pend q}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hnu : phase ≠ .atom "upgrading_tls") :
    ValidMachineAt
      (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "pending") (.atom "nil") entries))
      phase sid ssl (.atom "nil") .nil where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
  h_sid := by simp [Term.mapLookup_mapPut, hm.h_sid]
  h_ssl := by simp [Term.mapLookup_mapPut, hm.h_ssl]
  h_pend := by simp [Term.mapLookup_mapPut]
  h_q := mapLookup_put_same "queue" _ _
  session_has_id := hm.session_has_id
  upgrading_invariants := fun hp => absurd hp hnu
  closed_idle := fun _ => ⟨rfl, rfl⟩
  idle_empty_queue := fun _ => rfl
  valid_pend := trivial
  valid_q := trivial

private theorem ValidMachineAt.reset_phase_five {entries phase sid ssl pend q phase' sid' ssl'}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hsid : phase' = .atom "session_active" → sid' ≠ .atom "nil")
    (hnu : phase' ≠ .atom "upgrading_tls") :
    ValidMachineAt
      (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "pending") (.atom "nil")
          (Term.mapPut (.atom "ssl_enabled?") ssl'
            (Term.mapPut (.atom "session_id") sid'
              (Term.mapPut (.atom "phase") phase' entries)))))
      phase' sid' ssl' (.atom "nil") .nil where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut]
  h_sid := by simp [Term.mapLookup_mapPut]
  h_ssl := by simp [Term.mapLookup_mapPut]
  h_pend := by simp [Term.mapLookup_mapPut]
  h_q := mapLookup_put_same "queue" _ _
  session_has_id := hsid
  upgrading_invariants := fun hp => absurd hp hnu
  closed_idle := fun _ => ⟨rfl, rfl⟩
  idle_empty_queue := fun _ => rfl
  valid_pend := trivial
  valid_q := trivial

private theorem ValidMachineAt.enter_upgrading {entries phase sid ssl pend q sid' from_}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hsid : sid' ≠ .atom "nil") :
    ValidMachineAt
      (Term.mapPut (.atom "pending") (.tuple #[from_, .atom "upgrading_tls"])
        (Term.mapPut (.atom "ssl_enabled?") (.atom "false")
          (Term.mapPut (.atom "session_id") sid'
            (Term.mapPut (.atom "phase") (.atom "upgrading_tls") entries))))
      (.atom "upgrading_tls") sid' (.atom "false") (.tuple #[from_, .atom "upgrading_tls"]) q where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut]
  h_sid := by simp [Term.mapLookup_mapPut]
  h_ssl := by simp [Term.mapLookup_mapPut]
  h_pend := mapLookup_put_same "pending" _ _
  h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
  session_has_id := fun h => by simp at h
  upgrading_invariants := fun _ => ⟨hsid, from_, rfl⟩
  closed_idle := fun h => by simp at h
  idle_empty_queue := fun h => by simp at h
  valid_pend := trivial
  valid_q := hm.valid_q

private theorem ValidMachineAt.enter_session_from_upgrading {entries sid ssl pend q}
    (hm : ValidMachineAt entries (.atom "upgrading_tls") sid ssl pend q) :
    ValidMachineAt
      (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "pending") (.atom "nil")
          (Term.mapPut (.atom "ssl_enabled?") (.atom "true")
            (Term.mapPut (.atom "phase") (.atom "session_active") entries))))
      (.atom "session_active") sid (.atom "true") (.atom "nil") .nil where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut]
  h_sid := by simp [Term.mapLookup_mapPut, hm.h_sid]
  h_ssl := by simp [Term.mapLookup_mapPut]
  h_pend := by simp [Term.mapLookup_mapPut]
  h_q := mapLookup_put_same "queue" _ _
  session_has_id := fun _ => (hm.upgrading_invariants rfl).1
  upgrading_invariants := fun h => by simp at h
  closed_idle := fun h => by simp at h
  idle_empty_queue := fun _ => rfl
  valid_pend := trivial
  valid_q := trivial

-- ---------------------------------------------------------------------------
-- 3. Pure list & queue helper lemmas for `Machine.Lockdown`
-- ---------------------------------------------------------------------------

private theorem append_validQueue {q from_ req : Term} (hq : ValidQueue q) :
    ∃ q', Elixir.Cordial.Machine.Lockdown.«append/2» q (.tuple #[from_, req]) = .ok q' ∧ ValidQueue q' := by
  induction q with
  | nil => exact ⟨.cons (.tuple #[from_, req]) .nil, rfl, trivial⟩
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hq
      | cons a rest =>
        cases rest with
        | nil => cases hq
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            obtain ⟨q', hq', hv'⟩ := ih hq
            exact ⟨.cons (.tuple #[a, b]) q', by simp [Elixir.Cordial.Machine.Lockdown.«append/2», hq'], hv'⟩
          | cons _ _ => cases hq
    | _ => cases hq
  | _ => cases hq

private theorem append_validActions {phase xs item : Term}
    (hxs : ValidActions phase xs) (hi : ValidAction phase item) :
    ∃ ys, Elixir.Cordial.Machine.Lockdown.«append/2» xs item = .ok ys ∧ ValidActions phase ys := by
  induction xs with
  | nil => exact ⟨.cons item .nil, rfl, hi, trivial⟩
  | cons hd tl _ ih =>
    obtain ⟨hhd, htl⟩ := hxs
    obtain ⟨ys, hys, hv⟩ := ih htl
    exact ⟨.cons hd ys, by simp [Elixir.Cordial.Machine.Lockdown.«append/2», hys], hhd, hv⟩
  | _ => cases hxs

private theorem append_list_validActions {phase xs ys : Term}
    (hxs : ValidActions phase xs) (hys : ValidActions phase ys) :
    ∃ zs, Elixir.Cordial.Machine.Lockdown.«append_list/2» xs ys = .ok zs ∧ ValidActions phase zs := by
  induction xs with
  | nil => exact ⟨ys, rfl, hys⟩
  | cons hd tl _ ih =>
    obtain ⟨hhd, htl⟩ := hxs
    obtain ⟨zs, hzs, hv⟩ := ih htl
    exact ⟨.cons hd zs, by simp [Elixir.Cordial.Machine.Lockdown.«append_list/2», hzs], hhd, hv⟩
  | _ => cases hxs

private theorem fail_queue_validActions {q err : Term} (hq : ValidQueue q) :
    ∃ acts, Elixir.Cordial.Machine.Lockdown.«fail_queue/2» q err = .ok acts ∧
      ValidActions (.atom "closed") acts := by
  induction q with
  | nil => exact ⟨.nil, rfl, trivial⟩
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hq
      | cons a rest =>
        cases rest with
        | nil => cases hq
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            obtain ⟨acts, hacts, hv⟩ := ih hq
            exact ⟨.cons (.tuple #[.atom "reply", a, .tuple #[.atom "error", err]]) acts,
              by simp [Elixir.Cordial.Machine.Lockdown.«fail_queue/2», hacts], trivial, hv⟩
          | cons _ _ => cases hq
    | _ => cases hq
  | _ => cases hq

private theorem reverse2_validActions {phase xs acc : Term}
    (hxs : ValidActions phase xs) (hacc : ValidActions phase acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ ValidActions phase ys := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons hd tl _ ih =>
    obtain ⟨hhd, htl⟩ := hxs
    obtain ⟨ys, hys, hv⟩ := ih (acc := .cons hd acc) htl ⟨hhd, hacc⟩
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩
  | _ => cases hxs

private theorem reverse_validActions {phase xs : Term} (hxs : ValidActions phase xs) :
    ∃ ys, Erlang.lists.«reverse/1» xs = .ok ys ∧ ValidActions phase ys := by
  unfold Erlang.lists.«reverse/1»
  cases xs with
  | nil => exact ⟨.nil, rfl, trivial⟩
  | cons a rest =>
    cases rest with
    | nil => exact ⟨.cons a .nil, rfl, hxs⟩
    | cons b rest2 =>
      cases rest2 with
      | nil => exact ⟨.cons b (.cons a .nil), rfl, hxs.2.1, hxs.1, trivial⟩
      | cons c rest3 =>
        exact reverse2_validActions (acc := .cons b (.cons a .nil)) hxs.2.2 ⟨hxs.2.1, hxs.1, trivial⟩
      | _ => cases hxs.2.2
    | _ => cases hxs.2
  | _ => cases hxs

private theorem onlyReplies_validActions {phase xs : Term} (h : OnlyReplies xs) :
    ValidActions phase xs := by
  induction xs with
  | nil => trivial
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨ys⟩
      cases ys with
      | nil => cases h
      | cons t r1 =>
        cases t with
        | atom s =>
          by_cases hs : s = "reply"
          · subst hs
            cases r1 with
            | nil => cases h
            | cons a r2 =>
              cases r2 with
              | nil => cases h
              | cons b r3 =>
                cases r3 with
                | nil => exact ⟨trivial, ih h⟩
                | cons _ _ => cases h
          · simp [OnlyReplies, hs] at h
        | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem maybe_put_map (entries : List (Term × Term)) (k v : Term) :
    ∃ entries', Elixir.Cordial.Machine.Lockdown.«maybe_put/3» (.map entries) k v = .ok (.map entries') := by
  unfold Elixir.Cordial.Machine.Lockdown.«maybe_put/3»
  split
  · exact ⟨entries, rfl⟩
  · simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
      Erlang.maps.«put/3», Term.true]
    exact ⟨_, rfl⟩

private theorem map_get_ok (entries : List (Term × Term)) (k : Term) :
    ∃ v, Elixir.Map.«get/2» (.map entries) k = .ok v := by
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  cases h : Term.mapLookup entries k with
  | none =>
    simp [Term.getMapKeys_single, h]
  | some val =>
    simp [Term.getMapKeys_single, h]

private theorem isMember_connected_session (phase : Term)
    (h : Term.isMember phase [.atom "connected", .atom "session_active"] = Term.true) :
    phase ≠ .atom "closed" := by
  intro hc; subst hc; simp [Term.isMember, Term.true] at h

private theorem port_guard_bool (port : Term) :
    Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» port)
      (Lynx.Except.andAlso (Erlang.erlang.«>=/2» port (.integer 0))
        (Erlang.erlang.«=</2» port (.integer 65535))) = .ok Term.true ∨
    Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» port)
      (Lynx.Except.andAlso (Erlang.erlang.«>=/2» port (.integer 0))
        (Erlang.erlang.«=</2» port (.integer 65535))) = .ok Term.false := by
  cases port with
  | integer n =>
    simp only [Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      Erlang.erlang.«=</2_integers», Lynx.Except.andAlso, Term.true, Term.false]
    split
    · split <;> simp
    · simp
  | _ =>
    simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]

private theorem exact_eq_bool (a b : Term) :
    Erlang.erlang.«=:=/2» a b = .ok Term.true ∨
    Erlang.erlang.«=:=/2» a b = .ok Term.false := by
  unfold Erlang.erlang.«=:=/2»
  cases h : Term.compareExact (Term.fuel a b) a b <;> simp [h, Term.true, Term.false]

-- ---------------------------------------------------------------------------
-- 4. Pure preservation lemmas for `Machine.Lockdown`
-- ---------------------------------------------------------------------------

private theorem remove_queued_preserves {q from_ : Term} (hq : ValidQueue q) :
    Elixir.Cordial.Machine.Lockdown.«remove_queued/2» q from_ = .ok (.atom "not_found") ∨
    ∃ q', Elixir.Cordial.Machine.Lockdown.«remove_queued/2» q from_ = .ok (.tuple #[.atom "found", q']) ∧
      ValidQueue q' := by
  induction q with
  | nil =>
    left; rfl
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hq
      | cons f r1 =>
        cases r1 with
        | nil => cases hq
        | cons req r2 =>
          cases r2 with
          | nil =>
            unfold Elixir.Cordial.Machine.Lockdown.«remove_queued/2»
            dsimp only
            rcases exact_eq_bool from_ f with ht | hf
            · right
              refine ⟨tl, ?_, hq⟩
              simp only [ht, Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure]
            · simp only [hf, Lynx.Except.guard, Except.tryWith, Term.false]
              rcases ih hq with hnf | ⟨tl', hfound, hvtl'⟩
              · left
                simp only [hnf, pure, Except.pure, Except.bind, bind]; rfl
              · right
                refine ⟨.cons (.tuple #[f, req]) tl', ?_, hvtl'⟩
                simp only [hfound, pure, Except.pure, Except.bind, bind]; rfl
          | cons _ _ => cases hq
    | _ => cases hq
  | _ => cases hq

private theorem close_with_reply_preserves {entries phase sid ssl pend q replyAct}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hrep : ValidAction (.atom "closed") replyAct) :
    ∃ entries' sid' ssl' pend' q' acts,
      Elixir.Cordial.Machine.Lockdown.«close_with_reply/3» (.map entries) replyAct q =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") sid' ssl' pend' q' ∧
      ValidActions (.atom "closed") acts := by
  unfold Elixir.Cordial.Machine.Lockdown.«close_with_reply/3»
  obtain ⟨qacts, hqacts, hvq⟩ :=
    fail_queue_validActions (err := Term.map
      [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
       (.atom "__exception__", .atom "true"),
       (.atom "reason", .atom "closed"),
       (.atom "detail", .atom "nil")]) hm.valid_q
  obtain ⟨qacts', hqacts', hvq'⟩ := append_validActions hvq (item := .atom "close") rfl
  let e1 := Term.mapPut (.atom "phase") (.atom "closed") entries
  let e2 := Term.mapPut (.atom "session_id") (.atom "nil") e1
  let e3 := Term.mapPut (.atom "ssl_enabled?") (.atom "false") e2
  let e4 := Term.mapPut (.atom "pending") (.atom "nil") e3
  let e5 := Term.mapPut (.atom "queue") .nil e4
  have h1 : Erlang.maps.«update/3» (.atom "phase") (.atom "closed") (.map entries) = .ok (.map e1) :=
    update_of_lookup hm.h_phase
  have h2 : Erlang.maps.«update/3» (.atom "session_id") (.atom "nil") (.map e1) = .ok (.map e2) :=
    update_of_lookup (v := sid) (by simp [e1, Term.mapLookup_mapPut, hm.h_sid])
  have h3 : Erlang.maps.«update/3» (.atom "ssl_enabled?") (.atom "false") (.map e2) = .ok (.map e3) :=
    update_of_lookup (v := ssl) (by simp [e2, e1, Term.mapLookup_mapPut, hm.h_ssl])
  have h4 : Erlang.maps.«update/3» (.atom "pending") (.atom "nil") (.map e3) = .ok (.map e4) :=
    update_of_lookup (v := pend) (by simp [e3, e2, e1, Term.mapLookup_mapPut, hm.h_pend])
  have h5 : Erlang.maps.«update/3» (.atom "queue") .nil (.map e4) = .ok (.map e5) :=
    update_of_lookup (v := q) (by simp [e4, e3, e2, e1, Term.mapLookup_mapPut, hm.h_q])
  have hm' : ValidMachineAt e5 (.atom "closed") (.atom "nil") (.atom "false") (.atom "nil") .nil :=
    hm.reset_phase_five (fun h => by simp at h) (by simp)
  simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2», hqacts,
    Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
    h1, h2, h3, h4, h5, hqacts', Term.true, pure, Except.pure, Except.bind, bind]
  exact ⟨e5, .atom "nil", .atom "false", .atom "nil", .nil, .cons replyAct qacts',
    rfl, hm', hrep, hvq'⟩

private theorem fail_all_and_close_preserves {m err : Term} (hm : ValidMachine m) :
    ∃ entries sid ssl pend q acts,
      Elixir.Cordial.Machine.Lockdown.«fail_all_and_close/2» m err = .ok (.tuple #[.map entries, acts]) ∧
      ValidMachineAt entries (.atom "closed") sid ssl pend q ∧
      ValidActions (.atom "closed") acts := by
  rcases hm with ⟨entries, phase, sid, ssl, pend, q, rfl, hm⟩
  unfold Elixir.Cordial.Machine.Lockdown.«fail_all_and_close/2»
  simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.pure_def, hm.h_struct, hm.h_pend, hm.h_q, Option.bind_some, Option.getD_some]
  obtain ⟨qacts, hqacts, hvq⟩ := fail_queue_validActions (err := err) hm.valid_q
  obtain ⟨qacts', hqacts', hvq'⟩ := append_validActions hvq (item := .atom "close") rfl
  let e1 := Term.mapPut (.atom "phase") (.atom "closed") entries
  let e2 := Term.mapPut (.atom "session_id") (.atom "nil") e1
  let e3 := Term.mapPut (.atom "ssl_enabled?") (.atom "false") e2
  let e4 := Term.mapPut (.atom "pending") (.atom "nil") e3
  have h1 : Erlang.maps.«update/3» (.atom "phase") (.atom "closed") (.map entries) = .ok (.map e1) :=
    update_of_lookup hm.h_phase
  have h2 : Erlang.maps.«update/3» (.atom "session_id") (.atom "nil") (.map e1) = .ok (.map e2) :=
    update_of_lookup (v := sid) (by simp [e1, Term.mapLookup_mapPut, hm.h_sid])
  have h3 : Erlang.maps.«update/3» (.atom "ssl_enabled?") (.atom "false") (.map e2) = .ok (.map e3) :=
    update_of_lookup (v := ssl) (by simp [e2, e1, Term.mapLookup_mapPut, hm.h_ssl])
  have h4 : Erlang.maps.«update/3» (.atom "pending") (.atom "nil") (.map e3) = .ok (.map e4) :=
    update_of_lookup (v := pend) (by simp [e3, e2, e1, Term.mapLookup_mapPut, hm.h_pend])
  have h5 : Erlang.maps.«update/3» (.atom "queue") .nil (.map e4) = .ok (.map (Term.mapPut (.atom "queue") .nil e4)) :=
    update_of_lookup (v := q) (by simp [e4, e3, e2, e1, Term.mapLookup_mapPut, hm.h_q])
  have hv_final := hm.reset_phase_five (phase' := .atom "closed") (sid' := .atom "nil")
    (ssl' := .atom "false") (fun h => by simp at h) (by simp)
  cases hp : pend with
  | atom s =>
    have hv := hm.valid_pend; rw [hp] at hv
    by_cases hs : s = "nil"
    · subst hs
      obtain ⟨allActs, hallActs, hvall⟩ := append_list_validActions (xs := .nil) trivial hvq'
      simp only [hqacts, hqacts', hallActs, h1, h2, h3, h4, h5,
        Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure,
        Except.bind, bind]
      exact ⟨_, _, _, _, _, allActs, rfl, hv_final, hvall⟩
    · simp [ValidPending, hs] at hv
  | tuple arr =>
    rcases arr with ⟨xs⟩
    have hv := hm.valid_pend; rw [hp] at hv
    cases xs with
    | nil => cases hv
    | cons a r1 =>
      cases r1 with
      | nil => cases hv
      | cons b r2 =>
        cases r2 with
        | nil =>
          have hvp : ValidActions (.atom "closed")
              (.cons (.tuple #[.atom "reply", a, .tuple #[.atom "error", err]]) .nil) := ⟨trivial, trivial⟩
          obtain ⟨allActs, hallActs, hvall⟩ := append_list_validActions hvp hvq'
          simp only [Term.list, hqacts, hqacts', hallActs, h1, h2, h3, h4, h5,
            Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure,
            Except.bind, bind]
          exact ⟨_, _, _, _, _, allActs, rfl, hv_final, hvall⟩
        | cons _ _ => cases hv
  | _ =>
    have hv := hm.valid_pend; rw [hp] at hv; cases hv

/-- Result of `dispatch_one/3` from an idle (`pending == nil`) valid machine. -/
private theorem dispatch_one_preserves {entries phase sid ssl q from_ req}
    (hm : ValidMachineAt entries phase sid ssl (.atom "nil") q) :
    (∃ entries' phase' sid' ssl' pend' q' msg,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3» (.map entries) from_ req =
        .ok (.tuple #[.atom "in_flight", .map entries', .tuple #[.atom "send", msg]]) ∧
      ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
      pend' ≠ .atom "nil" ∧
      phase' ≠ .atom "upgrading_tls" ∧
      phase' ≠ .atom "closed") ∨
    (∃ reply,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3» (.map entries) from_ req =
        .ok (.tuple #[.atom "immediate", .map entries, .tuple #[.atom "reply", from_, reply]])) := by
  have hnu : phase ≠ .atom "upgrading_tls" := hm.phase_ne_upgrading_of_pend_nil
  have hup_pend : ∀ v, Erlang.maps.«update/3» (.atom "pending") v (.map entries) =
      .ok (.map (Term.mapPut (.atom "pending") v entries)) :=
    fun _ => update_of_lookup hm.h_pend
  have hup_phase : ∀ v, Erlang.maps.«update/3» (.atom "phase") v (.map entries) =
      .ok (.map (Term.mapPut (.atom "phase") v entries)) :=
    fun _ => update_of_lookup hm.h_phase
  have hup_phase_pend : ∀ p' v,
      Erlang.maps.«update/3» (.atom "pending") v (.map (Term.mapPut (.atom "phase") p' entries)) =
        .ok (.map (Term.mapPut (.atom "pending") v (Term.mapPut (.atom "phase") p' entries))) :=
    fun _ _ => update_of_lookup (v := .atom "nil") (by simp [Term.mapLookup_mapPut, hm.h_pend])
  have hstruct_phase :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hstruct_phase_sid :
      Term.getMapKeys [.atom "__struct__", .atom "phase", .atom "session_id"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase, sid] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, hm.h_sid, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»
  dsimp only
  -- Clause 1: query_type
  split
  · simp only [hstruct_phase]
    by_cases hmem : Term.isMember phase [.atom "connected", .atom "session_active"] = Term.true
    · have hnc := isMember_connected_session phase hmem
      simp only [hmem, Lynx.Except.guard, Except.tryWith,
        Elixir.Cordial.Machine.Lockdown.«base_request/1», Erlang.erlang.«is_map/1»,
        hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
      exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
    · simp only [Lynx.Except.guard, Except.tryWith]
      split
      · exfalso; exact hmem (by assumption)
      · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
        exact .inr ⟨_, rfl⟩
  · -- Clause 2: get_value
    split
    · rename_i dom key _
      simp only [hstruct_phase]
      by_cases hmem : Term.isMember phase [.atom "connected", .atom "session_active"] = Term.true
      · have hnc := isMember_connected_session phase hmem
        simp only [hmem, Lynx.Except.guard, Except.tryWith,
          Elixir.Cordial.Machine.Lockdown.«base_request/1», Erlang.erlang.«is_map/1»,
          hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
        obtain ⟨e1, he1⟩ := maybe_put_map _ _ dom
        rw [he1]; dsimp only
        obtain ⟨e2, he2⟩ := maybe_put_map e1 _ key
        rw [he2]; dsimp only
        exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
      · simp only [Lynx.Except.guard, Except.tryWith]
        split
        · exfalso; exact hmem (by assumption)
        · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
          exact .inr ⟨_, rfl⟩
    · -- Clause 3: pair
      split
      · simp only [hstruct_phase]
        split
        · rename_i hph_eq
          simp only [List.cons.injEq, and_true, true_and] at hph_eq
          have hnc : phase ≠ .atom "closed" := by rw [hph_eq]; simp
          simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
            Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
            Erlang.maps.«put/3», hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
          exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
        · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
          exact .inr ⟨_, rfl⟩
      · -- Clause 4: validate_pair
        split
        · simp only [hstruct_phase]
          split
          · rename_i hph_eq
            simp only [List.cons.injEq, and_true, true_and] at hph_eq
            have hnc : phase ≠ .atom "closed" := by rw [hph_eq]; simp
            simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
              Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
              Erlang.maps.«put/3», hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
            exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
          · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
            exact .inr ⟨_, rfl⟩
        · -- Clause 5: unpair
          split
          · simp only [hstruct_phase]
            split
            · rename_i hph_eq
              simp only [List.cons.injEq, and_true, true_and] at hph_eq
              have hnc : phase ≠ .atom "closed" := by rw [hph_eq]; simp
              simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
                Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
                Erlang.maps.«put/3», hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
              exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
            · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
              exact .inr ⟨_, rfl⟩
          · -- Clause 6: start_session
            split
            · simp only [hstruct_phase]
              split
              · simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
                  Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
                  Erlang.maps.«put/3», hup_phase, hup_phase_pend, Term.true,
                  pure, Except.pure, Except.bind, bind]
                exact .inl ⟨_, _, _, _, _, _, _, rfl,
                  hm.update_phase_pending (by simp) (by simp) (by simp), by simp, by simp, by simp⟩
              · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                exact .inr ⟨_, rfl⟩
            · -- Clause 7: start_service (connected)
              split
              · simp only [hstruct_phase]
                split
                · simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
                    pure, Except.pure, Except.bind, bind]
                  exact .inr ⟨_, rfl⟩
                · -- Clause 8: start_service (session_active)
                  split
                  · rename_i hph_eq
                    simp only [List.cons.injEq, and_true, true_and] at hph_eq
                    have hnc : phase ≠ .atom "closed" := by rw [hph_eq]; simp
                    simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
                      Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
                      Erlang.maps.«put/3», hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
                    exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
                  · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                    exact .inr ⟨_, rfl⟩
              · -- Clause 8 (when clause 7 didn't match)
                split
                · simp only [hstruct_phase]
                  split
                  · rename_i hph_eq
                    simp only [List.cons.injEq, and_true, true_and] at hph_eq
                    have hnc : phase ≠ .atom "closed" := by rw [hph_eq]; simp
                    simp only [Elixir.Cordial.Machine.Lockdown.«base_request/1»,
                      Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
                      Erlang.maps.«put/3», hup_pend, Term.true, pure, Except.pure, Except.bind, bind]
                    exact .inl ⟨_, _, _, _, _, _, _, rfl, hm.update_pending hnu hnc, by simp, hnu, hnc⟩
                  · simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                    exact .inr ⟨_, rfl⟩
                · -- Clause 9: stop_session
                  split
                  · simp only [hstruct_phase_sid]
                    split
                    · rename_i sid' hph_eq
                      simp only [List.cons.injEq, and_true, true_and] at hph_eq
                      rcases hph_eq with ⟨hph, rfl⟩
                      have hsid : sid ≠ .atom "nil" := hm.session_has_id hph
                      have hne : Erlang.erlang.«/=/2» sid (.atom "nil") = .ok Term.true := by
                        unfold Erlang.erlang.«/=/2»
                        simp [hsid, Term.true]
                      simp only [Lynx.Except.guard, Except.tryWith, hne,
                        Elixir.Cordial.Machine.Lockdown.«base_request/1», Erlang.erlang.«is_map/1»,
                        Erlang.maps.«put/3», hup_phase, hup_phase_pend, Term.true,
                        pure, Except.pure, Except.bind, bind]
                      exact .inl ⟨_, _, _, _, _, _, _, rfl,
                        hm.update_phase_pending (by simp) (by simp) (by simp), by simp, by simp, by simp⟩
                    · simp only [hstruct_phase, Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                      exact .inr ⟨_, rfl⟩
                  · -- Clause 10: fallback
                    simp only [hstruct_phase, Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                    exact .inr ⟨_, rfl⟩

/-- `drain_queue/3` preserves `ValidMachine` and emits only valid actions. -/
private theorem drain_queue_preserves {q entries phase sid ssl q0 revActs}
    (hq : ValidQueue q)
    (hm : ValidMachineAt entries phase sid ssl (.atom "nil") q0)
    (hrev : OnlyReplies revActs) :
    ∃ entries' phase' sid' ssl' pend' q' acts,
      Elixir.Cordial.Machine.Lockdown.«drain_queue/3» q (.map entries) revActs =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
      ValidActions phase' acts := by
  induction q generalizing revActs with
  | nil =>
    unfold Elixir.Cordial.Machine.Lockdown.«drain_queue/3»
    have hup := update_of_lookup hm.h_q (newV := .nil)
    obtain ⟨acts, hacts, hv⟩ := reverse_validActions (onlyReplies_validActions (phase := phase) hrev)
    simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith, hup, hacts,
      Term.true, pure, Except.pure, Except.bind, bind]
    exact ⟨_, phase, sid, ssl, .atom "nil", .nil, acts, rfl,
      hm.update_queue (.inr rfl) (fun _ => ⟨rfl, rfl⟩) trivial, hv⟩
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hq
      | cons from_ r1 =>
        cases r1 with
        | nil => cases hq
        | cons req r2 =>
          cases r2 with
          | nil =>
            unfold Elixir.Cordial.Machine.Lockdown.«drain_queue/3»
            rcases dispatch_one_preserves (from_ := from_) (req := req) hm with
              ⟨e', p', sid', ssl', pend', q', msg, hdisp, hm', hpend_ne, hnu, hnc⟩ |
              ⟨reply, hdisp⟩
            · have hup := update_of_lookup hm'.h_q (newV := tl)
              have hrev' : ValidActions p' (.cons (.tuple #[.atom "send", msg]) revActs) :=
                ⟨hnu, onlyReplies_validActions hrev⟩
              obtain ⟨acts, hacts, hv⟩ := reverse_validActions hrev'
              simp only [hdisp, Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
                hup, hacts, Term.true, pure, Except.pure, Except.bind, bind]
              exact ⟨_, p', sid', ssl', pend', tl, acts, rfl,
                hm'.update_queue (.inl hpend_ne) (fun hc => absurd hc hnc) hq, hv⟩
            · simp only [hdisp, Except.bind, bind]
              exact ih hq (revActs := .cons (.tuple #[.atom "reply", from_, reply]) revActs) hrev
          | cons _ _ => cases hq
    | _ => cases hq
  | _ => cases hq

set_option maxHeartbeats 800000 in
/-- `handle_response/4` preserves `ValidMachine` and emits only valid actions. -/
private theorem handle_response_preserves {entries phase sid ssl pend q from_ req msgEntries}
    (hm : ValidMachineAt entries phase sid ssl pend q)
    (hnu : phase ≠ .atom "upgrading_tls") :
    ∃ entries' phase' sid' ssl' pend' q' acts,
      Elixir.Cordial.Machine.Lockdown.«handle_response/4» (.map entries) from_ req (.map msgEntries) =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
      ValidActions phase' acts := by
  have hstruct_q :
      Term.getMapKeys [.atom "__struct__", .atom "queue"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_q, Option.bind_some, Option.getD_some]
  have hstruct_phase_q :
      Term.getMapKeys [.atom "__struct__", .atom "phase", .atom "queue"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase, q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, hm.h_q, Option.bind_some, Option.getD_some]
  have hstruct_phase_q_ssl :
      Term.getMapKeys [.atom "__struct__", .atom "phase", .atom "queue", .atom "ssl_enabled?"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase, q, ssl] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, hm.h_q, hm.h_ssl, Option.bind_some, Option.getD_some]
  have hu_phase : ∀ v, Erlang.maps.«update/3» (.atom "phase") v (.map entries) =
      .ok (.map (Term.mapPut (.atom "phase") v entries)) :=
    fun _ => update_of_lookup hm.h_phase
  have hu_sid : ∀ p v,
      Erlang.maps.«update/3» (.atom "session_id") v (.map (Term.mapPut (.atom "phase") p entries)) =
        .ok (.map (Term.mapPut (.atom "session_id") v (Term.mapPut (.atom "phase") p entries))) :=
    fun _ _ => update_of_lookup (v := sid) (by simp [Term.mapLookup_mapPut, hm.h_sid])
  have hu_ssl : ∀ p s v,
      Erlang.maps.«update/3» (.atom "ssl_enabled?") v
          (.map (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries))) =
        .ok (.map (Term.mapPut (.atom "ssl_enabled?") v
          (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries)))) :=
    fun _ _ _ => update_of_lookup (v := ssl) (by simp [Term.mapLookup_mapPut, hm.h_ssl])
  have hu_pend5 : ∀ p s l v,
      Erlang.maps.«update/3» (.atom "pending") v
          (.map (Term.mapPut (.atom "ssl_enabled?") l
            (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries)))) =
        .ok (.map (Term.mapPut (.atom "pending") v
          (Term.mapPut (.atom "ssl_enabled?") l
            (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries))))) :=
    fun _ _ _ _ => update_of_lookup (v := pend) (by simp [Term.mapLookup_mapPut, hm.h_pend])
  have hu_q5 : ∀ p s l pe v,
      Erlang.maps.«update/3» (.atom "queue") v
          (.map (Term.mapPut (.atom "pending") pe
            (Term.mapPut (.atom "ssl_enabled?") l
              (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries))))) =
        .ok (.map (Term.mapPut (.atom "queue") v
          (Term.mapPut (.atom "pending") pe
            (Term.mapPut (.atom "ssl_enabled?") l
              (Term.mapPut (.atom "session_id") s (Term.mapPut (.atom "phase") p entries)))))) :=
    fun _ _ _ _ _ => update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  have hu_pend2 : ∀ v, Erlang.maps.«update/3» (.atom "pending") v (.map entries) =
      .ok (.map (Term.mapPut (.atom "pending") v entries)) :=
    fun _ => update_of_lookup hm.h_pend
  have hu_q2 : ∀ pe v,
      Erlang.maps.«update/3» (.atom "queue") v (.map (Term.mapPut (.atom "pending") pe entries)) =
        .ok (.map (Term.mapPut (.atom "queue") v (Term.mapPut (.atom "pending") pe entries))) :=
    fun _ _ => update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  have hm_reset_conn := hm.reset_phase_five (phase' := .atom "connected") (sid' := .atom "nil")
    (ssl' := .atom "false") (fun h => by simp at h) (by simp)
  have hm_clear := hm.clear_pending_queue hnu
  -- Local shorthand tactics for the two dominant branch shapes
  let solveReset : ∀ res,
      ∃ entries' phase' sid' ssl' pend' q' acts,
        Elixir.Cordial.Machine.Lockdown.«drain_queue/3» q
          (.map (Term.mapPut (.atom "queue") .nil
            (Term.mapPut (.atom "pending") (.atom "nil")
              (Term.mapPut (.atom "ssl_enabled?") (.atom "false")
                (Term.mapPut (.atom "session_id") (.atom "nil")
                  (Term.mapPut (.atom "phase") (.atom "connected") entries))))))
          (.cons (.tuple #[.atom "reply", from_, res]) .nil) =
          .ok (.tuple #[.map entries', acts]) ∧
        ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
        ValidActions phase' acts :=
    fun res => drain_queue_preserves hm.valid_q hm_reset_conn
      (revActs := .cons (.tuple #[.atom "reply", from_, res]) .nil) trivial
  let solveClear : ∀ res,
      ∃ entries' phase' sid' ssl' pend' q' acts,
        Elixir.Cordial.Machine.Lockdown.«drain_queue/3» q
          (.map (Term.mapPut (.atom "queue") .nil
            (Term.mapPut (.atom "pending") (.atom "nil") entries)))
          (.cons (.tuple #[.atom "reply", from_, res]) .nil) =
          .ok (.tuple #[.map entries', acts]) ∧
        ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
        ValidActions phase' acts :=
    fun res => drain_queue_preserves hm.valid_q hm_clear
      (revActs := .cons (.tuple #[.atom "reply", from_, res]) .nil) trivial
  -- Unfold handle_response/4 and discharge every clause systematically.
  unfold Elixir.Cordial.Machine.Lockdown.«handle_response/4»
  dsimp only
  -- Helper: finish any reset-to-connected, clear-pending-queue, or close-with-reply branch
  let tryReset := fun res => solveReset res
  let tryClear := fun res => solveClear res
  let tryClose : ∀ res,
      ∃ entries' phase' sid' ssl' pend' q' acts,
        Elixir.Cordial.Machine.Lockdown.«close_with_reply/3» (.map entries)
          (.tuple #[.atom "reply", from_, res]) q =
          .ok (.tuple #[.map entries', acts]) ∧
        ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
        ValidActions phase' acts := fun res => by
    obtain ⟨e', sid', ssl', pend', q', acts, hc, hm', hva⟩ :=
      close_with_reply_preserves hm (replyAct := .tuple #[.atom "reply", from_, res]) trivial
    exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hc, hm', hva⟩
  -- Split through the clause chain cleanly:
  -- Every regular branch finishes via `tryReset`, `tryClear`, or `tryClose`;
  -- the two special branches (StartSession SSL, StartService Port) are discharged below.
  repeat any_goals (
    try simp only [hstruct_q, hstruct_phase_q, hstruct_phase_q_ssl]
    try (
      rename_i heq
      simp only [List.cons.injEq, and_true, true_and] at heq
      first | (rcases heq with ⟨_, rfl, _⟩) | (rcases heq with ⟨_, rfl⟩) | subst heq
    )
    first
    | (simp only [Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind];
       exact tryClose _)
    | (simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
          hu_phase, hu_sid, hu_ssl, hu_pend5, hu_q5, Elixir.Cordial.Error.«new/2»,
          Term.true, Term.list, Except.bind, bind];
       exact tryReset _)
    | (simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
          hu_pend2, hu_q2, Elixir.Cordial.Error.«new/2»,
          Term.true, Term.list, Except.bind, bind];
       exact tryClear _)
    | split)
  -- Discharge StartSession SSL branch:
  · rename_i bytes valid _heq
    let sid' := Term.bitstring bytes 0 valid
    have hsid_ne : sid' ≠ .atom "nil" := by simp [sid']
    obtain ⟨v, hv⟩ := map_get_ok msgEntries
      (.bitstring ⟨#[69, 110, 97, 98, 108, 101, 83, 101, 115, 115, 105, 111, 110, 83, 83, 76]⟩
        0 (Term.Bitstring.valid_aligned _))
    simp only [hv, Except.bind, bind]
    unfold Erlang.erlang.«==/2»
    dsimp only [Except.bind, bind]
    cases hssl : Term.equal (Term.fuel v (.atom "true")) v (.atom "true")
    · rw [ite_eq_right (by decide)]
      simp only [Term.false]
      have hm_sa := hm.reset_phase_five (phase' := .atom "session_active") (sid' := sid')
        (ssl' := .atom "false") (fun _ => hsid_ne) (by simp)
      simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard,
        Except.tryWith, hu_phase, hu_sid, hu_ssl, hu_pend5, hu_q5, Term.list, Term.true]
      exact drain_queue_preserves hm.valid_q hm_sa
        (revActs := .cons (.tuple #[.atom "reply", from_, .atom "ok"]) .nil) trivial
    · rw [ite_eq_left (by simp)]
      simp only [Term.true]
      simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
        hu_phase, hu_sid, hu_ssl, hu_pend5, pure, Except.pure, Term.list, Term.true]
      exact ⟨_, .atom "upgrading_tls", sid', .atom "false",
        .tuple #[from_, .atom "upgrading_tls"], q,
        .cons (.tuple #[.atom "upgrade_tls", _]) .nil, rfl,
        hm.enter_upgrading hsid_ne, ⟨rfl, trivial⟩⟩
  -- Discharge remaining branch(es):
  · exact tryClose _
  · rename_i port _heq
    rcases port_guard_bool port with hrange | hrange
    · obtain ⟨v, hv⟩ := map_get_ok msgEntries
        (.bitstring ⟨#[69, 110, 97, 98, 108, 101, 83, 101, 114, 118, 105, 99, 101, 83, 83, 76]⟩
          0 (Term.Bitstring.valid_aligned _))
      simp only [Lynx.Except.guard, Except.tryWith, hrange, hv,
        Erlang.erlang.«==/2», Erlang.erlang.«is_map/1», hu_pend2, hu_q2, Term.true,
        Term.list, pure, Except.pure, Except.bind, bind]
      exact tryClear _
    · simp only [Lynx.Except.guard, Except.tryWith, hrange, Term.false,
        Erlang.erlang.«is_map/1», hu_pend2, hu_q2, Elixir.Cordial.Error.«new/2»,
        Term.true, Term.list, Except.bind, bind]
      exact tryClear _

/-- `Machine.Lockdown.step/2` preserves `ValidMachine`, emits only valid actions,
and never leaves the `:closed` phase. -/
private theorem step_preserves {entries phase sid ssl pend q}
    (hm : ValidMachineAt entries phase sid ssl pend q) (event : Term) :
    ∃ entries' phase' sid' ssl' pend' q' acts,
      Elixir.Cordial.Machine.Lockdown.«step/2» (.map entries) event =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
      ValidActions phase' acts ∧
      (phase = .atom "closed" → phase' = .atom "closed") := by
  have hstruct :
      Term.getMapKeys [.atom "__struct__"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown"] := by
    simp only [Term.getMapKeys_single, hm.h_struct]; rfl
  have hstruct_phase :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hstruct_pend :
      Term.getMapKeys [.atom "__struct__", .atom "pending"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", pend] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_pend, Option.bind_some, Option.getD_some]
  have hstruct_pend_q :
      Term.getMapKeys [.atom "__struct__", .atom "pending", .atom "queue"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", pend, q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_pend, hm.h_q, Option.bind_some, Option.getD_some]
  have hstruct_q :
      Term.getMapKeys [.atom "__struct__", .atom "queue"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_q, Option.bind_some, Option.getD_some]
  have hstruct_pend_phase_q :
      Term.getMapKeys [.atom "__struct__", .atom "pending", .atom "phase", .atom "queue"] (.map entries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", pend, phase, q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_pend, hm.h_phase, hm.h_q, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Lockdown.«step/2»
  dsimp only
  -- Split by the exact event shapes handled by `step/2`.
  -- Clause 1: {:call, from, req}
  split
  · rename_i from_ req
    simp only [hstruct_phase]
    split
    · rename_i hph
      simp only [List.cons.injEq, and_true, true_and] at hph
      simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
        pure, Except.pure, Except.bind, bind, Term.list]
      exact ⟨entries, phase, sid, ssl, pend, q,
        .cons (.tuple #[.atom "reply", from_, .tuple #[.atom "error", _]]) .nil,
        rfl, hm, ⟨trivial, trivial⟩, fun _ => hph⟩
    · rename_i hnotClosed
      have hnc : phase ≠ .atom "closed" := fun hc => hnotClosed (by simp [hc])
      simp only [hstruct_pend_q]
      by_cases hpend_nil : pend = .atom "nil"
      · subst hpend_nil
        have heq_f : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok Term.false := by
          unfold Erlang.erlang.«/=/2»; simp [Term.false]
        simp only [heq_f, Lynx.Except.guard, Except.tryWith, Term.false]
        rcases dispatch_one_preserves (from_ := from_) (req := req) hm with
          ⟨e', p', sid', ssl', pend', q', msg, hdisp, hm', _hpne, hnu, _⟩ |
          ⟨reply, hdisp⟩
        · simp only [hdisp, pure, Except.pure, Except.bind, bind, Term.list]
          exact ⟨e', p', sid', ssl', pend', q', .cons (.tuple #[.atom "send", msg]) .nil,
            rfl, hm', ⟨hnu, trivial⟩, fun hc => absurd hc hnc⟩
        · simp only [hdisp, Except.bind, bind, Term.list]
          obtain ⟨e', p', sid', ssl', pend', q', acts, hdrain, hm', hv⟩ :=
            drain_queue_preserves hm.valid_q hm
              (revActs := .cons (.tuple #[.atom "reply", from_, reply]) .nil) trivial
          exact ⟨e', p', sid', ssl', pend', q', acts, hdrain, hm', hv, fun hc => absurd hc hnc⟩
      · have hne_t : Erlang.erlang.«/=/2» pend (.atom "nil") = .ok Term.true := by
          unfold Erlang.erlang.«/=/2»; simp [hpend_nil, Term.true]
        obtain ⟨q', hq', hvq'⟩ := append_validQueue (from_ := from_) (req := req) hm.valid_q
        have hup := update_of_lookup hm.h_q (newV := q')
        simp only [hne_t, Lynx.Except.guard, Except.tryWith, Term.true,
          hq', Erlang.erlang.«is_map/1», hup, pure, Except.pure, Except.bind, bind]
        exact ⟨_, phase, sid, ssl, pend, q', .nil, rfl,
          hm.update_queue (.inl hpend_nil) (fun hc => absurd hc hnc) hvq', trivial,
          fun hc => absurd hc hnc⟩
  · -- Not {:call, _, _}: Clauses 2 & 3 also match {:call, _, _} and cannot fire.
    split
    · simp_all
    · split
      · simp_all
      · -- Clause 4: :tls_upgraded
        split
        · simp only [hstruct_pend_phase_q]
          split
          · rename_i hmatch
            simp only [List.cons.injEq, and_true, true_and] at hmatch
            rcases hmatch with ⟨_, hph, rfl⟩
            subst hph
            let e1 := Term.mapPut (.atom "phase") (.atom "session_active") entries
            let e2 := Term.mapPut (.atom "ssl_enabled?") (.atom "true") e1
            let e3 := Term.mapPut (.atom "pending") (.atom "nil") e2
            have h1 : Erlang.maps.«update/3» (.atom "phase") (.atom "session_active") (.map entries) = .ok (.map e1) :=
              update_of_lookup hm.h_phase
            have h2 : Erlang.maps.«update/3» (.atom "ssl_enabled?") (.atom "true") (.map e1) = .ok (.map e2) :=
              update_of_lookup (v := ssl) (by simp [e1, Term.mapLookup_mapPut, hm.h_ssl])
            have h3 : Erlang.maps.«update/3» (.atom "pending") (.atom "nil") (.map e2) = .ok (.map e3) :=
              update_of_lookup (v := pend) (by simp [e2, e1, Term.mapLookup_mapPut, hm.h_pend])
            have h4 : Erlang.maps.«update/3» (.atom "queue") .nil (.map e3) = .ok (.map (Term.mapPut (.atom "queue") .nil e3)) :=
              update_of_lookup (v := q) (by simp [e3, e2, e1, Term.mapLookup_mapPut, hm.h_q])
            have hm' := hm.enter_session_from_upgrading
            simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Except.tryWith,
              h1, h2, h3, h4, Term.true, Except.bind, bind, Term.list]
            obtain ⟨e', p', sid', ssl', pend', q', acts, hdrain, hm'', hv⟩ :=
              drain_queue_preserves hm.valid_q hm'
                (revActs := .cons (.tuple #[.atom "reply", _, .atom "ok"]) .nil) trivial
            exact ⟨e', p', sid', ssl', pend', q', acts, hdrain, hm'', hv, fun hc => by simp at hc⟩
          · simp only [hstruct, pure, Except.pure]
            exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
        · -- Clause 5: {:tls_failed, reason}
          split
          · simp only [hstruct_phase]
            split
            · simp only [Elixir.Cordial.Error.«new/2», Except.bind, bind]
              obtain ⟨e', sid', ssl', pend', q', acts, hfail, hm', hv⟩ :=
                fail_all_and_close_preserves (err := _) hm.toValid
              exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hfail, hm', hv, fun _ => rfl⟩
            · simp only [hstruct, pure, Except.pure]
              exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
          · -- Clause 6: {:frame, msg}
            split
            · simp only [hstruct_phase]
              split
              · simp only [Elixir.Cordial.Error.«new/2», Except.bind, bind]
                obtain ⟨e', sid', ssl', pend', q', acts, hfail, hm', hv⟩ :=
                  fail_all_and_close_preserves (err := _) hm.toValid
                exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hfail, hm', hv, fun _ => rfl⟩
              · rename_i hnotUp
                have hnu : phase ≠ .atom "upgrading_tls" := fun hu => hnotUp (by simp [hu])
                split
                · simp only [hstruct_pend]
                  split
                  · have hnc : phase ≠ .atom "closed" := by
                      intro hc
                      have hnil := (hm.closed_idle hc).1
                      simp_all
                    obtain ⟨e', p', sid', ssl', pend', q', acts, hresp, hm', hv⟩ :=
                      handle_response_preserves hm hnu
                    exact ⟨e', p', sid', ssl', pend', q', acts, hresp, hm', hv, fun hc => absurd hc hnc⟩
                  · try simp only [hstruct_pend]
                    split
                    · simp only [pure, Except.pure]
                      exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
                    · simp only [hstruct, pure, Except.pure]
                      exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
                · simp only [hstruct_pend]
                  split
                  · simp only [pure, Except.pure]
                    exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
                  · simp only [hstruct, pure, Except.pure]
                    exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
            · -- Not {:frame, _}: Clauses 7 & 8 also match {:frame, _}
              split
              · simp_all
              · split
                · simp_all
                · -- Clause 9, 10, 11: {:timeout, from}
                  split
                  · simp only [hstruct_phase]
                    split
                    · rename_i hph
                      simp only [List.cons.injEq, and_true, true_and] at hph
                      simp only [pure, Except.pure]
                      exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, fun _ => hph⟩
                    · rename_i hnotClosed
                      have hnc : phase ≠ .atom "closed" := fun hc => hnotClosed (by simp [hc])
                      have handleRemoveQueued : ∀ tFrom : Term,
                          ∃ entries' phase' sid' ssl' pend' q' acts,
                            (do
                              let lg ← Elixir.Cordial.Machine.Lockdown.«remove_queued/2» q tFrom
                              match lg with
                              | .tuple ⟨[.atom "found", rest]⟩ => do
                                let s' ← Lynx.Except.guard (Erlang.erlang.«is_map/1» (.map entries))
                                  (fun _ => Erlang.maps.«update/3» (.atom "queue") rest (.map entries))
                                  (fun _ => Except.error (.error (Term.tuple #[.atom "badmap", .map entries])))
                                let err ← Elixir.Cordial.Error.«new/1» (.atom "timeout")
                                pure (Term.tuple #[s', Term.list [Term.tuple #[.atom "reply", tFrom, Term.tuple #[.atom "error", err]]]])
                              | .atom "not_found" => pure (Term.tuple #[.map entries, .nil])
                              | e => Except.error (.error (Term.tuple #[.atom "case_clause", e]))) =
                              .ok (.tuple #[.map entries', acts]) ∧
                            ValidMachineAt entries' phase' sid' ssl' pend' q' ∧
                            ValidActions phase' acts ∧
                            (phase = .atom "closed" → phase' = .atom "closed") := by
                        intro tFrom
                        rcases remove_queued_preserves (from_ := tFrom) hm.valid_q with hnf | ⟨q', hfound, hvq'⟩
                        · simp only [hnf, pure, Except.pure, Except.bind, bind]
                          exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩
                        · have hpend_ne : pend ≠ .atom "nil" := by
                            intro hnil
                            have hqnil := hm.idle_empty_queue hnil
                            subst hqnil
                            simp [Elixir.Cordial.Machine.Lockdown.«remove_queued/2»] at hfound
                          have hup := update_of_lookup hm.h_q (newV := q')
                          simp only [hfound, Erlang.erlang.«is_map/1», Lynx.Except.guard,
                            Except.tryWith, hup, Elixir.Cordial.Error.«new/1»,
                            Elixir.Cordial.Error.«new/2», Term.true, Term.list,
                            pure, Except.pure, Except.bind, bind]
                          exact ⟨_, phase, sid, ssl, pend, q',
                            .cons (.tuple #[.atom "reply", tFrom, .tuple #[.atom "error", _]]) .nil,
                            rfl, hm.update_queue (.inl hpend_ne) (fun hc => absurd hc hnc) hvq',
                            ⟨trivial, trivial⟩, fun hc => absurd hc hnc⟩
                      simp only [hstruct_pend_q]
                      split
                      · rename_i hpm
                        simp only [List.cons.injEq, and_true, true_and] at hpm
                        rcases hpm with ⟨_, rfl⟩
                        unfold Erlang.erlang.«=:=/2»
                        dsimp only [Lynx.Except.guard, Except.tryWith]
                        split
                        · simp only [Elixir.Cordial.Error.«new/1»,
                            Elixir.Cordial.Error.«new/2», pure, Except.pure, Except.bind, bind]
                          obtain ⟨e', sid', ssl', pend', q', acts, hcl, hm', hv⟩ :=
                            close_with_reply_preserves hm
                              (replyAct := .tuple #[.atom "reply", _, .tuple #[.atom "error", _]]) trivial
                          exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hcl, hm', hv, fun _ => rfl⟩
                        · simp only [hstruct_q]
                          exact handleRemoveQueued _
                      · simp only [hstruct_q]
                        exact handleRemoveQueued _
                  · -- Not {:timeout, _}: Clauses 10 & 11 also match {:timeout, _}
                    split
                    · simp_all
                    · split
                      · simp_all
                      · -- Clause 12 & 13: :closed
                        split
                        · simp only [hstruct_phase]
                          split
                          · rename_i hph
                            simp only [List.cons.injEq, and_true, true_and] at hph
                            simp only [pure, Except.pure]
                            exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, fun _ => hph⟩
                          · simp only [hstruct, Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
                              Except.bind, bind]
                            obtain ⟨e', sid', ssl', pend', q', acts, hfail, hm', hv⟩ :=
                              fail_all_and_close_preserves (err := _) hm.toValid
                            exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hfail, hm', hv, fun _ => rfl⟩
                        · -- Not :closed: Clause 13 also matches :closed
                          split
                          · simp_all
                          · -- Clause 14, 15, 16: {:error, _}
                            split
                            · simp only [hstruct_phase]
                              split
                              · rename_i hph
                                simp only [List.cons.injEq, and_true, true_and] at hph
                                simp only [pure, Except.pure]
                                exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, fun _ => hph⟩
                              · simp only [hstruct]
                                split
                                · obtain ⟨e', sid', ssl', pend', q', acts, hfail, hm', hv⟩ :=
                                    fail_all_and_close_preserves (err := _) hm.toValid
                                  exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hfail, hm', hv, fun _ => rfl⟩
                                · simp only [Elixir.Cordial.Error.«new/2», Except.bind, bind]
                                  obtain ⟨e', sid', ssl', pend', q', acts, hfail, hm', hv⟩ :=
                                    fail_all_and_close_preserves (err := _) hm.toValid
                                  exact ⟨e', .atom "closed", sid', ssl', pend', q', acts, hfail, hm', hv, fun _ => rfl⟩
                            · -- Not {:error, _}: Clauses 15 & 16 also match {:error, _}
                              split
                              · simp_all
                              · split
                                · simp_all
                                · -- Clause 17: fallback _other
                                  simp only [hstruct, pure, Except.pure]
                                  exact ⟨entries, phase, sid, ssl, pend, q, .nil, rfl, hm, trivial, id⟩

-- ---------------------------------------------------------------------------
-- 5. Server callbacks, client turns, and unbounded safety theorem
-- ---------------------------------------------------------------------------

/-- Shorthand for the law's dispatcher at call depth `depth`. -/
abbrev lawDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

/-! Dynamic `apply/3` evaluation lemmas for the law's `fun_table`. -/

private theorem apply_close (depth : Nat) (sock : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") (.atom "close") (Term.list [sock]) :
      Except Exception Term) =
      .ok (.atom "ok") := by
  cases depth <;> rfl

private theorem apply_send (depth : Nat) (sock frame timeout : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") (.atom "send")
      (Term.list [sock, frame, timeout]) :
      Except Exception Term) =
      Elixir.Cordial.LockdownConnLawDirectTransport.«send/3» sock frame timeout := by
  cases depth <;> rfl

private theorem apply_setopts (depth : Nat) (sock opts : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") (.atom "setopts") (Term.list [sock, opts]) :
      Except Exception Term) =
      Elixir.Cordial.LockdownConnLawDirectTransport.«setopts/2» sock opts := by
  cases depth <;> rfl

private theorem apply_upgrade_tls (depth : Nat) (sock creds timeout : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") (.atom "upgrade_tls")
      (Term.list [sock, creds, timeout]) :
      Except Exception Term) =
      Elixir.Cordial.LockdownConnLawDirectTransport.«upgrade_tls/3» sock creds timeout := by
  cases depth <;> rfl

private theorem upgrade_transport_tls_eq (depth : Nat) (sock creds timeout : Term) :
    Elixir.Cordial.Server.LockdownConn.«upgrade_transport_tls/4» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") sock creds timeout =
      Elixir.Cordial.LockdownConnLawDirectTransport.«upgrade_tls/3» sock creds timeout := by
  unfold Elixir.Cordial.Server.LockdownConn.«upgrade_transport_tls/4»
  exact apply_upgrade_tls depth sock creds timeout

private theorem apply_handle_msg (depth : Nat) (msg sock : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") (.atom "handle_msg") (Term.list [msg, sock]) :
      Except Exception Term) =
      Elixir.Cordial.LockdownConnLawDirectTransport.«handle_msg/2» msg sock := by
  cases depth <;> rfl

private theorem apply_encode (depth : Nat) (msg : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.Test.TupleCodec") (.atom "encode") (Term.list [msg]) :
      Except Exception Term) =
      Elixir.Cordial.Test.TupleCodec.«encode/1» msg := by
  cases depth <;> rfl

private theorem apply_decode (depth : Nat) (cs frame : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.Test.TupleCodec") (.atom "decode") (Term.list [cs, frame]) :
      Except Exception Term) =
      Elixir.Cordial.Test.TupleCodec.«decode/2» cs frame := by
  cases depth <;> rfl

private theorem apply_buffered (depth : Nat) (cs : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.Test.TupleCodec") (.atom "buffered?") (Term.list [cs]) :
      Except Exception Term) =
      Elixir.Cordial.Test.TupleCodec.«buffered?/1» cs := by
  cases depth <;> rfl

/-! Message-level helper lemmas for `connAllowed`. -/

/-- Any 2-tuple GenServer reply `{tag, reply}` satisfies `LockdownReceived`. -/
private theorem reply_allowed {target : PID} (tag reply : Term) :
    connAllowed.receives target (.tuple #[tag, reply]) :=
  serversAllowed_single fun _ h => by simp at h

/-- Any `$gen_call` 3-tuple satisfies `LockdownReceived`. -/
private theorem call_allowed {target : PID} (caller request : Term) :
    connAllowed.receives target (.tuple #[.atom "$gen_call", caller, request]) :=
  serversAllowed_single fun _ h => by simp at h

/-- A `{:continue, _}` return action delivers no mailbox/timeout messages. -/
private theorem continue_actionDelivers (cont : Term) :
    GenServer.ActionDelivers (connAllowed.receives [1]) (.tuple #[.atom "continue", cont]) :=
  ⟨fun _ h => by simp [GenServer.action] at h, fun _ h => by simp [GenServer.action] at h⟩

/-! `ValidStateAt` update helpers. -/

private theorem ValidStateAt.toValid {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) : ValidState (.map entries) :=
  ⟨entries, sock, buf, mach, timers, rfl, hs⟩

private theorem ValidStateAt.update_machine {entries sock buf mach timers mach'}
    (hs : ValidStateAt entries sock buf mach timers)
    (hm' : ValidMachine mach')
    :
    ValidStateAt (Term.mapPut (.atom "machine") mach' entries) sock buf mach' timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := mapLookup_put_same "machine" _ _
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hs.valid_sock
  valid_cstate := hs.valid_cstate
  valid_mach := hm'
  valid_timers := hs.valid_timers

private theorem ValidStateAt.update_socket {entries sock buf mach timers sock'}
    (hs : ValidStateAt entries sock buf mach timers)
    (hvs : ValidSocket sock') :
    ValidStateAt (Term.mapPut (.atom "socket") sock' entries) sock' buf mach timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := mapLookup_put_same "socket" _ _
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hvs
  valid_cstate := hs.valid_cstate
  valid_mach := hs.valid_mach
  valid_timers := hs.valid_timers

private theorem ValidStateAt.update_timers {entries sock buf mach timers timers'}
    (hs : ValidStateAt entries sock buf mach timers)
    (hvt : ValidTimers timers') :
    ValidStateAt (Term.mapPut (.atom "timers") timers' entries) sock buf mach timers' where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := mapLookup_put_same "timers" _ _
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hs.valid_sock
  valid_cstate := hs.valid_cstate
  valid_mach := hs.valid_mach
  valid_timers := hvt

private theorem ValidStateAt.update_cstate {entries sock buf mach timers cs'}
    (hs : ValidStateAt entries sock buf mach timers)
    (hvc : ValidCodecState cs') :
    ValidStateAt (Term.mapPut (.atom "codec_state") cs' entries) sock cs' mach timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := mapLookup_put_same "codec_state" _ _
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hs.valid_sock
  valid_cstate := hvc
  valid_mach := hs.valid_mach
  valid_timers := hs.valid_timers

private theorem ValidStateAt.update_meta {entries sock buf mach timers newMeta}
    (hs : ValidStateAt entries sock buf mach timers) :
    ValidStateAt (Term.mapPut (.atom "meta") newMeta entries) sock buf mach timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := ⟨newMeta, mapLookup_put_same "meta" _ _⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hs.valid_sock
  valid_cstate := hs.valid_cstate
  valid_mach := hs.valid_mach
  valid_timers := hs.valid_timers

private theorem ValidStateAt.update_owner_mon_nil {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) :
    ValidStateAt (Term.mapPut (.atom "owner_mon") (.atom "nil") entries) sock buf mach timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := by simp [Term.mapLookup_mapPut, hs.h_opener_mon]
  h_owner_mon := mapLookup_put_same "owner_mon" _ _
  valid_sock := hs.valid_sock
  valid_cstate := hs.valid_cstate
  valid_mach := hs.valid_mach
  valid_timers := hs.valid_timers

private theorem ValidStateAt.update_opener_mon_nil {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) :
    ValidStateAt (Term.mapPut (.atom "opener_mon") (.atom "nil") entries) sock buf mach timers where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_codec := by simp [Term.mapLookup_mapPut, hs.h_codec]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_cstate := by simp [Term.mapLookup_mapPut, hs.h_cstate]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  h_timers := by simp [Term.mapLookup_mapPut, hs.h_timers]
  h_meta := let ⟨m, hm⟩ := hs.h_meta; ⟨m, by simp [Term.mapLookup_mapPut, hm]⟩
  h_opener_mon := mapLookup_put_same "opener_mon" _ _
  h_owner_mon := by simp [Term.mapLookup_mapPut, hs.h_owner_mon]
  valid_sock := hs.valid_sock
  valid_cstate := hs.valid_cstate
  valid_mach := hs.valid_mach
  valid_timers := hs.valid_timers

private theorem cancel_timer_ref_yields (depth : Nat) {throwing : Term → Prop} (ref : Term) :
    Result.Yields connAllowed [1] (fun _ => True) throwing
      (Elixir.Cordial.Server.LockdownConn.«cancel_timer_ref/1» (lawDispatch depth) ref) := by
  unfold Elixir.Cordial.Server.LockdownConn.«cancel_timer_ref/1»
  cases ref with
  | reference id =>
    unfold Erlang.erlang.«cancel_timer/2»
    dsimp only [Term.list, Term.properList?, Term.cancelOptions, Option.bind_some, Bool.false_eq_true]
    refine (Result.Yields.request (returns := fun _ => True)
      (fun _ hs => by cases hs)
      (fun _ _ hm => by cases hm)
      (fun _ _ h => by cases h)
      fun _ => .ok trivial).bind fun _ _ => .ok trivial
  | _ => exact .ok trivial

private theorem cancel_all_timers_yields (depth : Nat) {throwing : Term → Prop} {timers : Term}
    (hvt : ValidTimers timers) :
    Result.Yields connAllowed [1] (fun _ => True) throwing
      (Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1» (lawDispatch depth) timers) := by
  induction timers with
  | nil =>
    unfold Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1»
    exact .ok trivial
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hvt
      | cons f r1 =>
        cases r1 with
        | nil => cases hvt
        | cons ref r2 =>
          cases r2 with
          | nil =>
            unfold Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1»
            refine (cancel_timer_ref_yields depth ref).bind fun _ _ => ih hvt
          | cons _ _ => cases hvt
    | _ => cases hvt
  | _ => cases hvt

private theorem pop_timer_preserves {timers from_ : Term} (hvt : ValidTimers timers) :
    Elixir.Cordial.Server.LockdownConn.«pop_timer/2» timers from_ = .ok (.atom "error") ∨
    ∃ ref rem,
      Elixir.Cordial.Server.LockdownConn.«pop_timer/2» timers from_ =
        .ok (.tuple #[.atom "ok", ref, rem]) ∧
      ValidTimers rem := by
  induction timers with
  | nil => left; rfl
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hvt
      | cons f r1 =>
        cases r1 with
        | nil => cases hvt
        | cons ref r2 =>
          cases r2 with
          | nil =>
            unfold Elixir.Cordial.Server.LockdownConn.«pop_timer/2»
            dsimp only
            rcases exact_eq_bool from_ f with ht | hf
            · right
              refine ⟨ref, tl, ?_, hvt⟩
              simp only [ht, Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure]
            · simp only [hf, Lynx.Except.guard, Except.tryWith, Term.false]
              rcases ih hvt with herr | ⟨ref', rem', hok, hvrem⟩
              · left
                simp only [herr, pure, Except.pure, Except.bind, bind]; rfl
              · right
                refine ⟨ref', .cons (.tuple #[f, ref]) rem', ?_, hvrem⟩
                simp only [hok, pure, Except.pure, Except.bind, bind]; rfl
          | cons _ _ => cases hvt
    | _ => cases hvt
  | _ => cases hvt

private theorem cancel_caller_timer_yields (depth : Nat) {throwing : Term → Prop}
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (from_ : Term) :
    Result.Yields connAllowed [1]
      (fun s => ∃ e' t', s = .map e' ∧ ValidStateAt e' sock buf mach t') throwing
      (Elixir.Cordial.Server.LockdownConn.«cancel_caller_timer/2» (lawDispatch depth)
        (.map entries) from_) := by
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "timers"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", timers] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_timers, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«cancel_caller_timer/2»
  dsimp only
  simp only [hkeys]
  rcases pop_timer_preserves (from_ := from_) hs.valid_timers with herr | ⟨ref, rem, hok, hvrem⟩
  · simp only [herr, Result.ofExcept_ok, Result.ok_bind, pure]
    exact .ok ⟨entries, timers, rfl, hs⟩
  · have hup := update_of_lookup hs.h_timers (newV := rem)
    simp only [hok, Result.ofExcept_ok, Result.ok_bind]
    refine (cancel_timer_ref_yields depth ref).bind fun _ _ => ?_
    simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup,
      Result.ofExcept_ok]
    exact .ok ⟨_, rem, rfl, hs.update_timers hvrem⟩

private theorem close_socket_yields (depth : Nat) {throwing : Term → Prop}
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) :
    Result.Yields connAllowed [1]
      (fun s => ∃ e' b', s = .map e' ∧ ValidStateAt e' (.atom "nil") b' mach .nil) throwing
      (Elixir.Cordial.Server.LockdownConn.«close_socket/1» (lawDispatch depth) (.map entries)) := by
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "timers",
        .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock, timers,
          .atom "Elixir.Cordial.LockdownConnLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, hs.h_timers, hs.h_transport,
      Option.bind_some, Option.getD_some]
  let e1 := Term.mapPut (.atom "socket") (.atom "nil") entries
  let e2 := Term.mapPut (.atom "timers") .nil e1
  have hup_s1 : Erlang.maps.«update/3» (.atom "socket") (.atom "nil") (.map entries) = .ok (.map e1) :=
    update_of_lookup hs.h_sock
  have hup_s2 : Erlang.maps.«update/3» (.atom "timers") .nil (.map e1) = .ok (.map e2) :=
    update_of_lookup (v := timers) (by simp [e1, Term.mapLookup_mapPut, hs.h_timers])
  have hvalid_s' : ValidStateAt e2 (.atom "nil") buf mach .nil :=
    (hs.update_socket (.inl rfl)).update_timers trivial
  unfold Elixir.Cordial.Server.LockdownConn.«close_socket/1»
  dsimp only
  simp only [hkeys]
  refine (cancel_all_timers_yields depth hs.valid_timers).bind fun _ _ => ?_
  rcases hs.valid_sock with rfl | rfl | rfl
  · have hne : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok Term.false := by
      unfold Erlang.erlang.«/=/2»; simp [Term.false]
    simp only [hne, Result.ofExcept_ok, Result.bind, bind, Term.false, Term.true,
      Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, hup_s1, pure]
    dsimp only [e1, e2] at hup_s2 ⊢
    simp only [hup_s2, Result.ofExcept_ok]
    exact .ok ⟨e2, buf, rfl, hvalid_s'⟩
  · have hne : Erlang.erlang.«/=/2» (.atom "plain_sock") (.atom "nil") = .ok Term.true := by
      unfold Erlang.erlang.«/=/2»; simp [Term.true]
    simp only [hne, Result.ofExcept_ok, Result.ok_bind, Term.true, pure]
    rw [apply_close]
    simp only [Result.ofExcept_ok, Result.bind, bind, Erlang.erlang.«is_map/1»,
      Result.guard_eq, Result.tryWith_ok, hup_s1, Term.true]
    dsimp only [e1, e2] at hup_s2 ⊢
    simp only [hup_s2, Result.ofExcept_ok]
    exact .ok ⟨e2, buf, rfl, hvalid_s'⟩
  · have hne : Erlang.erlang.«/=/2» (.atom "tls_sock") (.atom "nil") = .ok Term.true := by
      unfold Erlang.erlang.«/=/2»; simp [Term.true]
    simp only [hne, Result.ofExcept_ok, Result.ok_bind, Term.true, pure]
    rw [apply_close]
    simp only [Result.ofExcept_ok, Result.bind, bind, Erlang.erlang.«is_map/1»,
      Result.guard_eq, Result.tryWith_ok, hup_s1, Term.true]
    dsimp only [e1, e2] at hup_s2 ⊢
    simp only [hup_s2, Result.ofExcept_ok]
    exact .ok ⟨e2, buf, rfl, hvalid_s'⟩

private theorem execute_terminal_actions_yields (depth : Nat) {throwing : Term → Prop}
    {actions entries sock buf mEntries phase sid ssl pend q timers}
    (hs : ValidStateAt entries sock buf (.map mEntries) timers)
    (_hm : ValidMachineAt mEntries phase sid ssl pend q)
    (hva : ValidActions phase actions) :
    Result.Yields connAllowed [1] ValidState throwing
      (Elixir.Cordial.Server.LockdownConn.«execute_terminal_actions/2» (lawDispatch depth) actions (.map entries)) := by
  induction actions generalizing entries sock buf timers with
  | nil =>
    unfold Elixir.Cordial.Server.LockdownConn.«execute_terminal_actions/2»
    exact .ok hs.toValid
  | cons hd tl _ ih =>
    rcases hva with ⟨hv_hd, hv_tl⟩
    unfold Elixir.Cordial.Server.LockdownConn.«execute_terminal_actions/2»
    cases hd with
    | atom s =>
      by_cases hc : s = "close"
      · subst hc
        refine (close_socket_yields depth hs).bind fun s' hs' => ?_
        rcases hs' with ⟨e', b', rfl, hs'⟩
        exact ih hs' hv_tl
      · simp [ValidAction, hc] at hv_hd
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hv_hd
      | cons tag r1 =>
        cases tag with
        | atom s =>
          by_cases hrep : s = "reply"
          · subst hrep
            cases r1 with
            | nil => cases hv_hd
            | cons from_ r2 =>
              cases r2 with
              | nil => cases hv_hd
              | cons res r3 =>
                cases r3 with
                | nil =>
                  refine (cancel_caller_timer_yields depth hs from_).bind fun s' hs' => ?_
                  rcases hs' with ⟨e', t', rfl, hs'⟩
                  unfold Elixir.GenServer.«reply/2»
                  refine (GenServer.respondRecorded_yields (lawDispatch depth) (by simp [lawDispatch]) _ _
                    fun _ _ _ _ => reply_allowed _ _).bind fun _ _ => ?_
                  exact ih hs' hv_tl
                | cons _ _ => cases hv_hd
          · split
            · simp_all
            · simp_all
            · simp_all
            · rename_i heq
              simp only [Term.cons.injEq] at heq
              rw [← heq.2]
              exact ih hs hv_tl
            · simp_all
        | _ => cases hv_hd
    | _ => cases hv_hd
  | _ => cases hva

private theorem fail_terminal_yields (depth : Nat) {throwing : Term → Prop}
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (event : Term) :
    Result.Yields connAllowed [1] ValidState throwing
      (Elixir.Cordial.Server.LockdownConn.«fail_terminal/2» (lawDispatch depth) (.map entries) event) := by
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  obtain ⟨mEntries', phase', sid', ssl', pend', q', acts, hstep, hm', hva, -⟩ :=
    step_preserves hm event
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hup := update_of_lookup hs.h_mach (newV := .map mEntries')
  have hs' : ValidStateAt (Term.mapPut (.atom "machine") (.map mEntries') entries) sock buf (.map mEntries') timers :=
    hs.update_machine hm'.toValid
  unfold Elixir.Cordial.Server.LockdownConn.«fail_terminal/2»
  dsimp only
  simp only [hkeys, hstep, Result.ofExcept_ok, Result.ok_bind,
    Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup]
  exact execute_terminal_actions_yields depth hs' hm' hva

/-- Postcondition for `execute_actions/2` and `step_and_execute/2`. -/
private def ExecReturn : Term → Prop
  | .tuple ⟨[.atom "ok", s]⟩ => ValidState s
  | .tuple ⟨[.atom "closed", s]⟩ => ValidState s
  | .tuple ⟨[.atom "upgrade_tls", _, s]⟩ => ValidState s
  | _ => False

private theorem encode_and_send_ok (depth : Nat) {sock msg : Term}
    (hopen : sock = .atom "plain_sock" ∨ sock = .atom "tls_sock") :
    Elixir.Cordial.Server.LockdownConn.«encode_and_send/4» (lawDispatch depth)
      (.atom "Elixir.Cordial.Test.TupleCodec")
      (.atom "Elixir.Cordial.LockdownConnLawDirectTransport") sock msg =
      .ok (.atom "ok") := by
  rcases hopen with rfl | rfl <;> cases depth <;> rfl

private theorem execute_actions_yields (depth : Nat) {throwing : Term → Prop}
    {actions entries sock buf mEntries phase sid ssl pend q timers}
    (hs : ValidStateAt entries sock buf (.map mEntries) timers)
    (hm : ValidMachineAt mEntries phase sid ssl pend q)
    (hva : ValidActions phase actions) :
    Result.Yields connAllowed [1] ExecReturn throwing
      (Elixir.Cordial.Server.LockdownConn.«execute_actions/2» (lawDispatch depth) actions (.map entries)) := by
  have hphase_key := mapLookup_getMapKeys hm.h_phase
  induction actions generalizing entries sock buf timers with
  | nil =>
    have hmach_key := mapLookup_getMapKeys hs.h_mach
    unfold Elixir.Cordial.Server.LockdownConn.«execute_actions/2»
    dsimp only
    simp only [hmach_key, hphase_key, Result.ok_bind, pure]
    unfold Erlang.erlang.«==/2»
    simp only [Result.ofExcept_ok, Result.ok_bind]
    cases Term.equal (Term.fuel phase (.atom "closed")) phase (.atom "closed")
    · rw [ite_eq_right (by decide)]
      simp only [Term.false]
      exact .ok hs.toValid
    · rw [ite_eq_left (by simp)]
      simp only [Term.true]
      exact .ok hs.toValid
  | cons hd tl _ ih =>
    have hmach_key := mapLookup_getMapKeys hs.h_mach
    have hsock_key := mapLookup_getMapKeys hs.h_sock
    have hcodec_key := mapLookup_getMapKeys hs.h_codec
    have htrans_key := mapLookup_getMapKeys hs.h_transport
    rcases hva with ⟨hv_hd, hv_tl⟩
    unfold Elixir.Cordial.Server.LockdownConn.«execute_actions/2»
    dsimp only
    cases hd with
    | atom s =>
      have hs_eq : s = "close" := by
        by_cases h : s = "close"
        · exact h
        · simp [ValidAction, h] at hv_hd
      subst hs_eq
      refine (close_socket_yields depth hs).bind fun s' hs' => ?_
      rcases hs' with ⟨e', b', rfl, hs'⟩
      refine (execute_terminal_actions_yields depth hs' hm hv_tl).bind fun res hres => ?_
      exact .ok hres
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hv_hd
      | cons tag r1 =>
        cases tag with
        | atom s =>
          by_cases hrep : s = "reply"
          · subst hrep
            cases r1 with
            | nil => cases hv_hd
            | cons from_ r2 =>
              cases r2 with
              | nil => cases hv_hd
              | cons res r3 =>
                cases r3 with
                | nil =>
                  refine (cancel_caller_timer_yields depth hs from_).bind fun s' hs' => ?_
                  rcases hs' with ⟨e', t', rfl, hs'⟩
                  unfold Elixir.GenServer.«reply/2»
                  refine (GenServer.respondRecorded_yields (lawDispatch depth) (by simp [lawDispatch]) _ _
                    fun _ _ _ _ => reply_allowed _ _).bind fun _ _ => ?_
                  exact ih hs' hv_tl
                | cons _ _ => cases hv_hd
          · by_cases hsend : s = "send"
            · subst hsend
              cases r1 with
              | nil => cases hv_hd
              | cons msg r2 =>
                cases r2 with
                | nil =>
                  have hnu : phase ≠ .atom "upgrading_tls" := hv_hd
                  have heq_up : Erlang.erlang.«==/2» phase (.atom "upgrading_tls") = .ok Term.false := by
                    unfold Erlang.erlang.«==/2»
                    simp [hnu, Term.false]
                  simp only [hmach_key, hphase_key, heq_up, Result.ofExcept_ok, Result.ok_bind,
                    Term.false, pure, hsock_key, hcodec_key, htrans_key]
                  rcases hs.valid_sock with rfl | rfl | rfl
                  · have heq_nil : Erlang.erlang.«==/2» (.atom "nil") (.atom "nil") = .ok Term.true := by
                      simp
                    simp only [heq_nil, Result.ofExcept_ok, Result.ok_bind, Term.true]
                    exact (fail_terminal_yields depth hs (.atom "closed")).bind fun res hres => .ok hres
                  · have heq_nil : Erlang.erlang.«==/2» (.atom "plain_sock") (.atom "nil") = .ok Term.false := by
                      unfold Erlang.erlang.«==/2»; simp [Term.false]
                    simp only [heq_nil, Result.ofExcept_ok, Result.ok_bind, Term.false,
                      encode_and_send_ok depth (.inl rfl)]
                    exact ih hs hv_tl
                  · have heq_nil : Erlang.erlang.«==/2» (.atom "tls_sock") (.atom "nil") = .ok Term.false := by
                      unfold Erlang.erlang.«==/2»; simp [Term.false]
                    simp only [heq_nil, Result.ofExcept_ok, Result.ok_bind, Term.false,
                      encode_and_send_ok depth (.inr rfl)]
                    exact ih hs hv_tl
                | cons _ _ => cases hv_hd
            · by_cases hup : s = "upgrade_tls"
              · subst hup
                cases r1 with
                | nil => cases hv_hd
                | cons pr r2 =>
                  cases r2 with
                  | nil =>
                    exact .ok hs.toValid
                  | cons _ _ => cases hv_hd
              · simp [ValidAction, hrep, hsend, hup] at hv_hd
        | _ => cases hv_hd
    | _ => cases hv_hd
  | _ => cases hva

private theorem step_and_execute_yields (depth : Nat) {throwing : Term → Prop}
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (event : Term) :
    Result.Yields connAllowed [1] ExecReturn throwing
      (Elixir.Cordial.Server.LockdownConn.«step_and_execute/2» (lawDispatch depth) (.map entries) event) := by
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  obtain ⟨mEntries', phase', sid', ssl', pend', q', acts, hstep, hm', hva, -⟩ :=
    step_preserves hm event
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hup := update_of_lookup hs.h_mach (newV := .map mEntries')
  have hs' : ValidStateAt (Term.mapPut (.atom "machine") (.map mEntries') entries) sock buf (.map mEntries') timers :=
    hs.update_machine hm'.toValid
  unfold Elixir.Cordial.Server.LockdownConn.«step_and_execute/2»
  dsimp only
  simp only [hkeys, hstep, Result.ofExcept_ok, Result.ok_bind,
    Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup]
  exact execute_actions_yields depth hs' hm' hva

private theorem rearm_or_close_yields (depth : Nat) {state : Term} (hs : ValidState state) :
    Result.Yields connAllowed [1] (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«rearm_or_close/1» (lawDispatch depth) state) := by
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  have hkeys_sock :
      Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkeys_mach :
      Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hkeys_phase :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkeys_st :
      Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock,
          .atom "Elixir.Cordial.LockdownConnLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, hs.h_transport, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«rearm_or_close/1»
  dsimp only
  rcases hs.valid_sock with rfl | rfl | rfl
  · simp only [hkeys_sock]
    exact .ok hs.toValid
  · simp only [hkeys_sock]
    split
    · rename_i hc; simp at hc
    · simp only [hkeys_mach, hkeys_phase]
      split
      · exact .ok hs.toValid
      · simp only [hkeys_st, Elixir.Cordial.Server.Helpers.«arm_socket/2»]
        rw [apply_setopts]
        simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«setopts/2»,
          Result.ofExcept_ok, pure, Except.pure, Except.bind, bind]
        dsimp only [Result.bind, bind]
        exact .ok hs.toValid
  · simp only [hkeys_sock]
    split
    · rename_i hc; simp at hc
    · simp only [hkeys_mach, hkeys_phase]
      split
      · exact .ok hs.toValid
      · simp only [hkeys_st, Elixir.Cordial.Server.Helpers.«arm_socket/2»]
        rw [apply_setopts]
        simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«setopts/2»,
          Result.ofExcept_ok, pure, Except.pure, Except.bind, bind]
        dsimp only [Result.bind, bind]
        exact .ok hs.toValid

private theorem protocol_request_bool (req : Term) :
    Elixir.Cordial.Server.LockdownConn.«protocol_request?/1» req = .ok (.atom "true") ∨
    Elixir.Cordial.Server.LockdownConn.«protocol_request?/1» req = .ok (.atom "false") := by
  unfold Elixir.Cordial.Server.LockdownConn.«protocol_request?/1»
  split <;> simp [pure, Except.pure]

private theorem valid_timeout_bool (t : Term) :
    Elixir.Cordial.Server.LockdownConn.«valid_timeout?/1» t = .ok (.atom "true") ∨
    Elixir.Cordial.Server.LockdownConn.«valid_timeout?/1» t = .ok (.atom "false") := by
  unfold Elixir.Cordial.Server.LockdownConn.«valid_timeout?/1»
  cases t with
  | atom s =>
    by_cases h : s = "infinity"
    · subst h; left; rfl
    · right; simp [h, Erlang.erlang.«is_integer/1», Lynx.Except.andAlso,
        Term.false, pure, Except.pure]
  | integer n =>
    by_cases hge : (0 : Int) ≤ n
    · left
      simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», hge,
        Lynx.Except.andAlso, Term.true, pure, Except.pure]
    · right
      simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», hge,
        Lynx.Except.andAlso, Term.true, Term.false, pure, Except.pure]
  | _ =>
    right
    simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso,
      Term.false, pure, Except.pure]

private theorem in_queue_bool {q from_ : Term} (hq : ValidQueue q) :
    Elixir.Cordial.Server.LockdownConn.«in_queue?/2» q from_ = .ok (.atom "true") ∨
    Elixir.Cordial.Server.LockdownConn.«in_queue?/2» q from_ = .ok (.atom "false") := by
  induction q with
  | nil => right; rfl
  | cons hd tl _ ih =>
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hq
      | cons f r1 =>
        cases r1 with
        | nil => cases hq
        | cons req r2 =>
          cases r2 with
          | nil =>
            unfold Elixir.Cordial.Server.LockdownConn.«in_queue?/2»
            dsimp only
            rcases exact_eq_bool from_ f with ht | hf
            · left
              simp only [ht, Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure]
            · simp only [hf, Lynx.Except.guard, Except.tryWith, Term.false]
              exact ih hq
          | cons _ _ => cases hq
    | _ => cases hq
  | _ => cases hq

private theorem caller_waiting_bool {mEntries phase sid ssl pend q from_}
    (hm : ValidMachineAt mEntries phase sid ssl pend q) :
    Elixir.Cordial.Server.LockdownConn.«caller_waiting?/2» (.map mEntries) from_ = .ok (.atom "true") ∨
    Elixir.Cordial.Server.LockdownConn.«caller_waiting?/2» (.map mEntries) from_ = .ok (.atom "false") := by
  have hkeys_p :
      Term.getMapKeys [.atom "__struct__", .atom "pending"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", pend] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_pend, Option.bind_some, Option.getD_some]
  have hkeys_q :
      Term.getMapKeys [.atom "__struct__", .atom "queue"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_q, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«caller_waiting?/2»
  dsimp only
  simp only [hkeys_p]
  split
  · rename_i pFrom _pReq _heq
    rcases exact_eq_bool from_ pFrom with ht | hf
    · left
      simp only [ht, Lynx.Except.guard, Except.tryWith, Term.true, pure, Except.pure]
    · simp only [hf, Lynx.Except.guard, Except.tryWith, Term.false, hkeys_q]
      exact in_queue_bool hm.valid_q
  · simp only [hkeys_q]
    exact in_queue_bool hm.valid_q

private theorem isMember_true_fn :
    Term.isMember (.atom "true") [.atom "false", .atom "nil"] = Term.false := rfl

private theorem isMember_false_fn :
    Term.isMember (.atom "false") [.atom "false", .atom "nil"] = Term.true := rfl

private theorem maybe_arm_timer_yields (depth : Nat) {throwing : Term → Prop}
    {state from_ timeout : Term} (hs : ValidState state) :
    Result.Yields connAllowed [1] ValidState throwing
      (Elixir.Cordial.Server.LockdownConn.«maybe_arm_timer/3» (lawDispatch depth) state from_ timeout) := by
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "machine", .atom "timers"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries, timers] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, hs.h_timers, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«maybe_arm_timer/3»
  dsimp only
  cases timeout with
  | atom s =>
    by_cases hinf : s = "infinity"
    · subst hinf; exact .ok hs.toValid
    · split
      · rename_i heq; simp [hinf] at heq
      · simp only [hkeys, Erlang.erlang.«is_integer/1», Result.ofExcept_ok, Result.andAlso,
          Result.guard_eq, Result.tryWith_ok, Term.false]
        exact .error fun _ h => by cases h
  | integer n =>
    simp only [hkeys]
    by_cases hge : (0 : Int) ≤ n
    · simp only [Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», hge, ↓reduceIte,
        Result.ofExcept_ok, Result.andAlso, Result.guard_eq, Result.tryWith_ok, Term.true]
      rcases caller_waiting_bool (from_ := from_) hm with hcw | hcw
      · simp only [hcw, Result.ofExcept_ok, Result.ok_bind, isMember_true_fn, Term.false]
        unfold Erlang.erlang.«self/0»
        refine Result.Yields.get fun env hpid _ => ?_
        dsimp only [Result.ok_bind, Result.bind, bind]
        rw [hpid]
        unfold Erlang.erlang.«send_after/3» Term.sendAfter
        dsimp only [Result.bind, bind]
        split
        · exact .error fun _ h => by cases h
        · split
          · exact .error fun _ h => by cases h
          · refine Result.Yields.request
              (fun _ hst => by cases hst)
              (fun target msg hmsg => by
                rcases hmsg with ⟨rfl, rfl⟩
                exact serversAllowed_single fun _ h => by simp at h)
              (fun _ _ h => by cases h)
              fun ref => ?_
            have hup := update_of_lookup hs.h_timers (newV := .cons (.tuple #[from_, ref]) timers)
            dsimp only [Result.bind]
            simp only [Erlang.erlang.«is_map/1», Result.ofExcept_ok,
              Result.tryWith_ok, Term.true, hup]
            exact .ok (hs.update_timers (timers' := .cons (.tuple #[from_, ref]) timers) hs.valid_timers).toValid
      · simp only [hcw, Result.ofExcept_ok, Result.ok_bind, isMember_false_fn, Term.true, pure]
        exact .ok hs.toValid
    · simp only [Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», hge, ↓reduceIte,
        Result.ofExcept_ok, Result.andAlso, Result.guard_eq, Result.tryWith_ok, Term.true, Term.false]
      exact .error fun _ h => by cases h
  | _ =>
    simp only [hkeys, Erlang.erlang.«is_integer/1», Result.ofExcept_ok, Result.andAlso,
      Result.guard_eq, Result.tryWith_ok, Term.false]
    exact .error fun _ h => by cases h

private theorem handle_protocol_call_yields (depth : Nat)
    {entries sock buf mEntries phase sid ssl pend q timers}
    (hs : ValidStateAt entries sock buf (.map mEntries) timers)
    (hm : ValidMachineAt mEntries phase sid ssl pend q)
    (req timeout caller : Term) :
    Result.Yields connAllowed [1]
      (GenServer.CallReturn ValidState (connAllowed.receives [1]))
      (GenServer.CallReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_protocol_call/4» (lawDispatch depth)
        req timeout caller (.map entries)) := by
  have hkeys_m :
      Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hkeys_s :
      Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkeys_p :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«handle_protocol_call/4»
  dsimp only
  simp only [hkeys_m, hkeys_p]
  split
  · refine (step_and_execute_yields depth hs (.tuple #[.atom "call", caller, req])).bind fun res hres => ?_
    cases res with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hres
      | cons tag r1 =>
        cases tag with
        | atom s =>
          by_cases hok : s = "ok"
          · subst hok
            cases r1 with
            | nil => cases hres
            | cons ns r2 =>
              cases r2 with
              | nil => exact .ok ⟨hres, trivial⟩
              | cons _ _ => cases hres
          · by_cases hcl : s = "closed"
            · subst hcl
              cases r1 with
              | nil => cases hres
              | cons ns r2 =>
                cases r2 with
                | nil => exact .ok ⟨hres, trivial⟩
                | cons _ _ => cases hres
            · by_cases hup : s = "upgrade_tls"
              · subst hup
                cases r1 with
                | nil => cases hres
                | cons pr r2 =>
                  cases r2 with
                  | nil => cases hres
                  | cons ns r3 =>
                    cases r3 with
                    | nil => exact .ok ⟨⟨hres, continue_actionDelivers _⟩, trivial⟩
                    | cons _ _ => cases hres
              · simp [ExecReturn, hok, hcl, hup] at hres
        | _ => cases hres
    | _ => cases hres
  · simp only [hkeys_s]
    split
    · simp only [Elixir.Cordial.Error.«new/2», pure]
      exact .ok ⟨trivial, hs.toValid⟩
    · refine (step_and_execute_yields depth hs (.tuple #[.atom "call", caller, req])).bind fun res hres => ?_
      cases res with
      | tuple arr =>
        rcases arr with ⟨xs⟩
        cases xs with
        | nil => cases hres
        | cons tag r1 =>
          cases tag with
          | atom s =>
            by_cases hok : s = "ok"
            · subst hok
              cases r1 with
              | nil => cases hres
              | cons ns r2 =>
                cases r2 with
                | nil =>
                  refine (maybe_arm_timer_yields depth hres).bind fun ns' hns' => ?_
                  exact .ok ⟨hns', trivial⟩
                | cons _ _ => cases hres
            · by_cases hcl : s = "closed"
              · subst hcl
                cases r1 with
                | nil => cases hres
                | cons ns r2 =>
                  cases r2 with
                  | nil => exact .ok ⟨hres, trivial⟩
                  | cons _ _ => cases hres
              · by_cases hup : s = "upgrade_tls"
                · subst hup
                  cases r1 with
                  | nil => cases hres
                  | cons pr r2 =>
                    cases r2 with
                    | nil => cases hres
                    | cons ns r3 =>
                      cases r3 with
                      | nil =>
                        refine (maybe_arm_timer_yields depth hres).bind fun ns' hns' => ?_
                        exact .ok ⟨⟨hns', continue_actionDelivers _⟩, trivial⟩
                      | cons _ _ => cases hres
                · simp [ExecReturn, hok, hcl, hup] at hres
          | _ => cases hres
      | _ => cases hres

/-- With no opener monitored, `release_opener/1` hands the state back unchanged. -/
private theorem release_opener_nil (depth : Nat) {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) :
    Elixir.Cordial.Server.LockdownConn.«release_opener/1» (lawDispatch depth) (.map entries) =
      .ok (.tuple #[.atom "ok", .map entries]) := by
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "opener_mon"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .atom "nil"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_opener_mon, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«release_opener/1»
  simp only [hkeys]
  rfl

/-- `attach_socket/2` on an unattached conn either arms the new socket or
closes it and fails the machine; both results keep `ValidState`. -/
private theorem attach_socket_yields (depth : Nat) {throwing : Term → Prop}
    {entries buf mach timers} (newSock : Term)
    (hs : ValidStateAt entries (.atom "nil") buf mach timers) :
    Result.Yields connAllowed [1]
      (fun res =>
        (∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') ∨
        (∃ err st', res = .tuple #[.atom "error", err, st'] ∧ ValidState st'))
      throwing
      (Elixir.Cordial.Server.LockdownConn.«attach_socket/2» (lawDispatch depth) (.map entries) newSock) := by
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn",
          .atom "Elixir.Cordial.LockdownConnLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_transport, Option.bind_some, Option.getD_some]
  have hup := update_of_lookup (newV := newSock) hs.h_sock
  have hupNil := update_of_lookup (newV := .atom "nil") hs.h_sock
  have hsNil := hs.update_socket (sock' := .atom "nil") (.inl rfl)
  unfold Elixir.Cordial.Server.LockdownConn.«attach_socket/2»
    Elixir.Cordial.Server.Helpers.«arm_socket/2»
  simp only [hkeys]
  rw [apply_setopts]
  unfold Elixir.Cordial.LockdownConnLawDirectTransport.«setopts/2»
  split
  · simp only [pure, Except.pure, Result.ofExcept_ok, Result.bind, bind,
      Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup]
    exact .ok (.inl ⟨_, rfl, (hs.update_socket (.inr (.inl rfl))).toValid⟩)
  · simp only [pure, Except.pure, Result.ofExcept_ok, Result.bind, bind,
      Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup]
    exact .ok (.inl ⟨_, rfl, (hs.update_socket (.inr (.inr rfl))).toValid⟩)
  · simp only [pure, Except.pure]
    rw [apply_close]
    simp only [Result.ofExcept_ok, Erlang.erlang.«is_map/1», Result.guard_eq,
      Result.tryWith_ok, Term.true, hupNil]
    refine (fail_terminal_yields depth hsNil _).bind fun st' hst' => ?_
    exact .ok (.inr ⟨_, st', rfl, hst'⟩)

private theorem handle_call_yields (depth : Nat) (request caller state : Term)
    (hs : ValidState state) :
    Result.Yields connAllowed [1]
      (GenServer.CallReturn ValidState (connAllowed.receives [1]))
      (GenServer.CallReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_call/3» (lawDispatch depth) request caller state) := by
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  have hkeys_ms :
      Term.getMapKeys [.atom "__struct__", .atom "machine", .atom "socket"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries, sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkeys_m :
      Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hkeys_p :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«handle_call/3»
  dsimp only
  -- Clause 1..3: {:attach, _}
  split
  · simp only [hkeys_ms]
    split
    · rename_i hms
      simp only [List.cons.injEq, and_true, true_and] at hms
      rcases hms with ⟨rfl, hsock_nil⟩
      simp only [hkeys_p]
      split
      · subst hsock_nil
        rw [release_opener_nil depth hs]
        simp only [Result.ok_bind]
        refine (attach_socket_yields depth _ hs).bind fun res hres => ?_
        rcases hres with ⟨st', rfl, hst'⟩ | ⟨err, st', rfl, hst'⟩
        · exact .ok ⟨trivial, hst'⟩
        · exact .ok ⟨trivial, hst'⟩
      · simp only [hkeys_m, hkeys_p]
        split
        · simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2», pure]
          exact .ok ⟨trivial, hs.toValid⟩
        · simp only [Elixir.Cordial.Error.«new/2», pure]
          exact .ok ⟨trivial, hs.toValid⟩
    · simp only [hkeys_m, hkeys_p]
      split
      · simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2», pure]
        exact .ok ⟨trivial, hs.toValid⟩
      · simp only [Elixir.Cordial.Error.«new/2», pure]
        exact .ok ⟨trivial, hs.toValid⟩
  · -- Not {:attach, _}: Clauses 2 & 3 also match {:attach, _}
    split
    · simp_all
    · split
      · simp_all
      · -- Clause 7: :phase
        split
        · simp only [hkeys_m, hkeys_p, pure]
          exact .ok ⟨trivial, hs.toValid⟩
        · -- Clause 8 ({:request, req, timeout}) & Clause 9 (bare req)
          have handleReqTuple : ∀ req timeout,
              Result.Yields connAllowed [1]
                (GenServer.CallReturn ValidState (connAllowed.receives [1]))
                (GenServer.CallReturn ValidState (connAllowed.receives [1]))
                (do
                  let _10 ←
                    Result.andAlso (Result.ofExcept (Elixir.Cordial.Server.LockdownConn.«protocol_request?/1» req))
                      (Result.ofExcept (Elixir.Cordial.Server.LockdownConn.«valid_timeout?/1» timeout)) true
                  Result.guard (Result.ok (Term.isMember _10 [.atom "false", .atom "nil"]))
                    (fun _ => do
                      let err ← Result.ofExcept (Elixir.Cordial.Error.«new/2» (.atom "invalid_request")
                        (.tuple #[.atom "request", req, timeout]))
                      pure (.tuple #[.atom "reply", .tuple #[.atom "error", err], .map entries]))
                    (fun _ =>
                      Elixir.Cordial.Server.LockdownConn.«handle_protocol_call/4» (lawDispatch depth)
                        req timeout caller (.map entries))) := by
            intro req timeout
            rcases protocol_request_bool req with hpr | hpr
            · rcases valid_timeout_bool timeout with hvt | hvt
              · simp only [hpr, hvt, Result.ofExcept_ok, Result.andAlso,
                  Result.guard_eq, Result.tryWith_ok]
                exact handle_protocol_call_yields depth hs hm req timeout caller
              · simp only [hpr, hvt, Result.ofExcept_ok, Result.andAlso,
                  Result.guard_eq, Result.tryWith_ok, Elixir.Cordial.Error.«new/2», pure]
                exact .ok ⟨trivial, hs.toValid⟩
            · simp only [hpr, Result.ofExcept_ok, Result.andAlso,
                Result.guard_eq, Result.tryWith_ok, Elixir.Cordial.Error.«new/2», pure]
              exact .ok ⟨trivial, hs.toValid⟩
          have handleBareReq : ∀ req,
              Result.Yields connAllowed [1]
                (GenServer.CallReturn ValidState (connAllowed.receives [1]))
                (GenServer.CallReturn ValidState (connAllowed.receives [1]))
                (do
                  let lg ← Result.ofExcept (Elixir.Cordial.Server.LockdownConn.«protocol_request?/1» req)
                  Result.guard (Result.ok (Term.isMember lg [.atom "false", .atom "nil"]))
                    (fun _ => do
                      let err ← Result.ofExcept (Elixir.Cordial.Error.«new/2» (.atom "invalid_request") req)
                      pure (.tuple #[.atom "reply", .tuple #[.atom "error", err], .map entries]))
                    (fun _ =>
                      Elixir.Cordial.Server.LockdownConn.«handle_protocol_call/4» (lawDispatch depth)
                        req (.atom "infinity") caller (.map entries))) := by
            intro req
            rcases protocol_request_bool req with hpr | hpr
            · simp only [hpr, Result.ofExcept_ok, Result.ok_bind, Result.guard_eq,
                Result.tryWith_ok, isMember_true_fn, Term.false]
              exact handle_protocol_call_yields depth hs hm req (.atom "infinity") caller
            · simp only [hpr, Result.ofExcept_ok, Result.ok_bind, Result.guard_eq,
                Result.tryWith_ok, isMember_false_fn, Term.true,
                Elixir.Cordial.Error.«new/2», pure]
              exact .ok ⟨trivial, hs.toValid⟩
          obtain ⟨curMeta, hmeta⟩ := hs.h_meta
          have hkeys_meta :
              Term.getMapKeys [.atom "__struct__", .atom "meta"] (.map entries) =
                [.atom "Elixir.Cordial.Server.LockdownConn", curMeta] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil,
              Option.bind_eq_bind, Option.pure_def, hs.h_struct, hmeta, Option.bind_some,
              Option.getD_some]
          have hkeys_s :
              Term.getMapKeys [.atom "__struct__"] (.map entries) =
                [.atom "Elixir.Cordial.Server.LockdownConn"] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil,
              Option.bind_eq_bind, Option.pure_def, hs.h_struct, Option.bind_some,
              Option.getD_some]
          -- Clause 8: :meta
          split
          · simp only [hkeys_meta, pure]
            exact .ok ⟨trivial, hs.toValid⟩
          · -- Clause 9: {:put_meta, new_meta}
            split
            · simp only [hkeys_s, Erlang.erlang.«is_map/1», Result.guard_eq,
                Result.tryWith_ok, Term.true, update_of_lookup hmeta, Result.ofExcept_ok,
                Result.ok_bind, pure]
              exact .ok ⟨trivial, hs.update_meta.toValid⟩
            · -- Clause 10 ({:request, req, timeout}) & Clause 11 (bare req)
              split
              · exact handleReqTuple _ _
              · exact handleBareReq _

private theorem cancel_timer_remaining_yields (depth : Nat) {throwing : Term → Prop} (ref : Term) :
    Result.Yields connAllowed [1] (fun _ => True) throwing
      (Elixir.Cordial.Server.LockdownConn.«cancel_timer_remaining/1» (lawDispatch depth) ref) := by
  unfold Elixir.Cordial.Server.LockdownConn.«cancel_timer_remaining/1»
  cases ref with
  | reference id =>
    unfold Erlang.erlang.«cancel_timer/1»
    exact Result.Yields.request
      (fun _ hs => by cases hs)
      (fun _ _ hm => by cases hm)
      (fun _ _ h => by cases h)
      fun _ => .ok trivial
  | _ => exact .ok trivial

private theorem tls_deadline_expired_yields (depth : Nat) {throwing : Term → Prop} (ref : Term) :
    Result.Yields connAllowed [1] (fun v => v = Term.true ∨ v = Term.false) throwing
      (Elixir.Cordial.Server.LockdownConn.«tls_deadline_expired?/1» (lawDispatch depth) ref) := by
  unfold Elixir.Cordial.Server.LockdownConn.«tls_deadline_expired?/1»
  cases ref with
  | atom s =>
    by_cases h : s = "nil"
    · subst h; exact .ok (.inr rfl)
    · split
      · rename_i heq; simp [h] at heq
      · rename_i _ heq; simp at heq
      · exact .ok (.inl rfl)
  | reference id =>
    unfold Erlang.erlang.«cancel_timer/1»
    refine (Result.Yields.request (returns := fun _ => True)
      (fun _ hs => by cases hs)
      (fun _ _ hm => by cases hm)
      (fun _ _ h => by cases h)
      fun _ => .ok trivial).bind fun v _ => ?_
    unfold Erlang.erlang.«==/2»
    cases Term.equal (Term.fuel v (.atom "false")) v (.atom "false")
    · exact .ok (.inr rfl)
    · exact .ok (.inl rfl)
  | _ => exact .ok (.inl rfl)

private theorem tls_timeout_error_bool (reason : Term) :
    Elixir.Cordial.Server.LockdownConn.«tls_timeout_error?/1» reason = .ok Term.true ∨
    Elixir.Cordial.Server.LockdownConn.«tls_timeout_error?/1» reason = .ok Term.false := by
  unfold Elixir.Cordial.Server.LockdownConn.«tls_timeout_error?/1»
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr rfl

private def BudgetReturn (sock buf mach : Term) : Term → Prop
  | .tuple ⟨[.atom "expired", s]⟩ =>
    ∃ e' t', s = .map e' ∧ ValidStateAt e' sock buf mach t'
  | .tuple ⟨[.atom "ok", _, _, s]⟩ =>
    ∃ e' t', s = .map e' ∧ ValidStateAt e' sock buf mach t'
  | _ => False

private theorem take_tls_upgrade_budget_yields (depth : Nat) {throwing : Term → Prop}
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (from_ : Term) :
    Result.Yields connAllowed [1] (BudgetReturn sock buf mach) throwing
      (Elixir.Cordial.Server.LockdownConn.«take_tls_upgrade_budget/2» (lawDispatch depth)
        (.map entries) from_) := by
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "timers"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", timers] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_timers, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«take_tls_upgrade_budget/2»
  dsimp only
  simp only [hkeys]
  rcases pop_timer_preserves (from_ := from_) hs.valid_timers with herr | ⟨ref, rem, hok, hvrem⟩
  · simp only [herr, Result.ofExcept_ok, Result.ok_bind, pure]
    exact .ok ⟨entries, timers, rfl, hs⟩
  · have hup := update_of_lookup hs.h_timers (newV := rem)
    have hs' := hs.update_timers hvrem
    simp only [hok, Result.ofExcept_ok, Result.ok_bind, Erlang.erlang.«is_map/1»,
      Result.guard_eq, Result.tryWith_ok, Term.true, hup]
    refine (cancel_timer_remaining_yields depth ref).bind fun v _ => ?_
    cases v with
    | integer n =>
      by_cases hgt : (0 : Int) < n
      · have hgt' : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.true := by
          unfold Erlang.erlang.«>/2»
          have hcmp : compare n (0 : Int) = .gt := by
            simp only [compare, compareOfLessAndEq]
            split
            · omega
            · split
              · omega
              · rfl
          simp [hcmp, Term.true]
        simp only [Erlang.erlang.«is_integer/1», hgt', Result.ofExcept_ok, Result.andAlso,
          Term.true]
        dsimp only [Result.bind, bind, Result.guard, Result.tryWith]
        unfold Erlang.erlang.«self/0»
        refine Result.Yields.get fun env hpid _ => ?_
        dsimp only [Result.ok_bind, Result.bind, bind]
        rw [hpid]
        unfold Erlang.erlang.«send_after/3» Term.sendAfter
        dsimp only [Result.bind, bind]
        split
        · exact .error fun _ h => by cases h
        · split
          · exact .error fun _ h => by cases h
          · refine Result.Yields.request
              (fun _ hst => by cases hst)
              (fun target msg hmsg => by
                rcases hmsg with ⟨rfl, rfl⟩
                exact serversAllowed_single fun _ h => by simp at h)
              (fun _ _ h => by cases h)
              fun _dref => .ok ⟨_, rem, rfl, hs'⟩
      · have hgt' : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.false := by
          unfold Erlang.erlang.«>/2»
          have hcmp : compare n (0 : Int) ≠ .gt := by
            simp only [compare, compareOfLessAndEq]
            split
            · decide
            · split
              · decide
              · omega
          simp [hcmp, Term.false]
        simp only [Erlang.erlang.«is_integer/1», hgt', Result.ofExcept_ok, Result.andAlso,
          Term.true, Term.false, pure]
        dsimp only [Result.bind, bind, Result.guard, Result.tryWith]
        exact .ok ⟨_, rem, rfl, hs'⟩
    | _ =>
      simp only [Erlang.erlang.«is_integer/1», Result.ofExcept_ok, Result.andAlso,
        Term.false, pure]
      dsimp only [Result.bind, bind, Result.guard, Result.tryWith]
      exact .ok ⟨_, rem, rfl, hs'⟩

private theorem complete_tls_upgrade_yields (depth : Nat)
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«complete_tls_upgrade/1» (lawDispatch depth)
        (.map entries)) := by
  unfold Elixir.Cordial.Server.LockdownConn.«complete_tls_upgrade/1»
  refine (step_and_execute_yields depth hs (.atom "tls_upgraded")).bind fun res hres => ?_
  cases res with
  | tuple arr =>
    rcases arr with ⟨xs⟩
    cases xs with
    | nil => cases hres
    | cons tag r1 =>
      cases tag with
      | atom s =>
        by_cases hok : s = "ok"
        · subst hok
          cases r1 with
          | nil => cases hres
          | cons ns r2 =>
            cases r2 with
            | nil => exact rearm_or_close_yields depth hres
            | cons _ _ => cases hres
        · by_cases hcl : s = "closed"
          · subst hcl
            cases r1 with
            | nil => cases hres
            | cons ns r2 =>
              cases r2 with
              | nil => exact .ok hres
              | cons _ _ => cases hres
          · by_cases hup : s = "upgrade_tls"
            · subst hup
              cases r1 with
              | nil => cases hres
              | cons pr r2 =>
                cases r2 with
                | nil => cases hres
                | cons ns r3 =>
                  cases r3 with
                  | nil => exact .ok ⟨hres, continue_actionDelivers _⟩
                  | cons _ _ => cases hres
            · simp [ExecReturn, hok, hcl, hup] at hres
      | _ => cases hres
  | _ => cases hres

private theorem handle_tls_upgrade_error_yields (depth : Nat)
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (from_ timeout reason : Term) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_tls_upgrade_error/4» (lawDispatch depth)
        (.map entries) from_ timeout reason) := by
  unfold Elixir.Cordial.Server.LockdownConn.«handle_tls_upgrade_error/4»
  dsimp only
  have hne_bool :
      Erlang.erlang.«/=/2» timeout (.atom "infinity") = .ok Term.true ∨
      Erlang.erlang.«/=/2» timeout (.atom "infinity") = .ok Term.false := by
    unfold Erlang.erlang.«/=/2»
    cases Term.equal (Term.fuel timeout (.atom "infinity")) timeout (.atom "infinity") <;>
      simp [Term.true, Term.false]
  rcases hne_bool with hne | hne
  · rcases tls_timeout_error_bool reason with hto | hto
    · simp only [hne, hto, Result.ofExcept_ok, Result.andAlso, Term.true]
      dsimp only [Result.bind, bind]
      simp only [Result.guard_eq, Result.tryWith_ok]
      exact (fail_terminal_yields depth hs (.tuple #[.atom "timeout", from_])).bind fun _ hres => .ok hres
    · simp only [hne, hto, Result.ofExcept_ok, Result.andAlso, Term.true, Term.false]
      dsimp only [Result.bind, bind]
      simp only [Result.guard_eq, Result.tryWith_ok]
      split
      · dsimp only [pure, Result.bind, bind]
        exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
      · dsimp only [pure, Result.bind, bind]
        exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
  · simp only [hne, Result.ofExcept_ok, Result.andAlso, Term.false]
    dsimp only [Result.bind, bind]
    simp only [Result.guard_eq, Result.tryWith_ok]
    split
    · dsimp only [pure, Result.bind, bind]
      exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
    · dsimp only [pure, Result.bind, bind]
      exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres

private theorem run_tls_upgrade_yields (depth : Nat)
    {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers)
    (hopen : sock = .atom "plain_sock" ∨ sock = .atom "tls_sock")
    (pair_record from_ timeout deadline_ref : Term) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«run_tls_upgrade/7» (lawDispatch depth)
        (.map entries) (.atom "Elixir.Cordial.LockdownConnLawDirectTransport")
        sock pair_record from_ timeout deadline_ref) := by
  unfold Elixir.Cordial.Server.LockdownConn.«run_tls_upgrade/7»
  rw [upgrade_transport_tls_eq]
  rcases hopen with rfl | rfl
  · simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«upgrade_tls/3»]
    split
    · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
      exact (cancel_timer_ref_yields depth deadline_ref).bind fun _ _ =>
        handle_tls_upgrade_error_yields depth hs from_ timeout (.atom "tls_handshake_failed")
    · have hup_sock := update_of_lookup hs.h_sock (newV := .atom "tls_sock")
      have hs_tls : ValidStateAt (Term.mapPut (.atom "socket") (.atom "tls_sock") entries)
          (.atom "tls_sock") buf mach timers :=
        hs.update_socket (.inr (.inr rfl))
      simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind,
        Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup_sock]
      refine (tls_deadline_expired_yields depth deadline_ref).bind fun expired hexp => ?_
      rcases hexp with rfl | rfl
      · dsimp only [Term.true, Result.bind, bind, Result.guard, Result.tryWith, Term.isMember]
        exact (fail_terminal_yields depth hs_tls (.tuple #[.atom "timeout", from_])).bind
          fun _ hres => .ok hres
      · dsimp only [Term.false, Result.bind, bind, Result.guard, Result.tryWith, Term.isMember]
        exact complete_tls_upgrade_yields depth hs_tls
    · exfalso; rename_i h2 _; exact h2 rfl
  · simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«upgrade_tls/3»,
      pure, Except.pure]
    dsimp only [Result.bind, bind, Result.ofExcept]
    exact (cancel_timer_ref_yields depth deadline_ref).bind fun _ _ =>
      handle_tls_upgrade_error_yields depth hs from_ timeout (.atom "already_tls")

private theorem handle_continue_yields (depth : Nat) (cont state : Term)
    (hs : ValidState state) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_continue/2» (lawDispatch depth) cont state) := by
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  have hkeys_mst :
      Term.getMapKeys [.atom "__struct__", .atom "machine", .atom "socket", .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .map mEntries, sock,
          .atom "Elixir.Cordial.LockdownConnLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, hs.h_sock, hs.h_transport, Option.bind_some,
      Option.getD_some]
  unfold Elixir.Cordial.Server.LockdownConn.«handle_continue/2»
  dsimp only
  split
  · rename_i pair_record
    simp only [hkeys_mst]
    split
    · rename_i from_ _
      rcases hs.valid_sock with rfl | rfl | rfl
      · have hne : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok Term.false := by
          unfold Erlang.erlang.«/=/2»; simp [Term.false]
        simp only [hne, Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok, Term.false, pure]
        exact .ok hs.toValid
      · have hne : Erlang.erlang.«/=/2» (.atom "plain_sock") (.atom "nil") = .ok Term.true := by
          unfold Erlang.erlang.«/=/2»; simp [Term.true]
        simp only [hne, Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok, Term.true]
        refine (take_tls_upgrade_budget_yields depth hs from_).bind fun res hres => ?_
        cases res with
        | tuple arr =>
          rcases arr with ⟨xs⟩
          cases xs with
          | nil => cases hres
          | cons tag r1 =>
            cases tag with
            | atom s =>
              by_cases hexp : s = "expired"
              · subst hexp
                cases r1 with
                | nil => cases hres
                | cons ns r2 =>
                  cases r2 with
                  | nil =>
                    rcases hres with ⟨e', t', rfl, hs'⟩
                    exact (fail_terminal_yields depth hs' (.tuple #[.atom "timeout", from_])).bind
                      fun _ hfin => .ok hfin
                  | cons _ _ => cases hres
              · by_cases hok : s = "ok"
                · subst hok
                  cases r1 with
                  | nil => cases hres
                  | cons to_ r2 =>
                    cases r2 with
                    | nil => cases hres
                    | cons dref r3 =>
                      cases r3 with
                      | nil => cases hres
                      | cons ns r4 =>
                        cases r4 with
                        | nil =>
                          rcases hres with ⟨e', t', rfl, hs'⟩
                          exact run_tls_upgrade_yields depth hs' (.inl rfl) pair_record from_ to_ dref
                        | cons _ _ => cases hres
                · simp [BudgetReturn, hexp, hok] at hres
            | _ => cases hres
        | _ => cases hres
      · have hne : Erlang.erlang.«/=/2» (.atom "tls_sock") (.atom "nil") = .ok Term.true := by
          unfold Erlang.erlang.«/=/2»; simp [Term.true]
        simp only [hne, Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok, Term.true]
        refine (take_tls_upgrade_budget_yields depth hs from_).bind fun res hres => ?_
        cases res with
        | tuple arr =>
          rcases arr with ⟨xs⟩
          cases xs with
          | nil => cases hres
          | cons tag r1 =>
            cases tag with
            | atom s =>
              by_cases hexp : s = "expired"
              · subst hexp
                cases r1 with
                | nil => cases hres
                | cons ns r2 =>
                  cases r2 with
                  | nil =>
                    rcases hres with ⟨e', t', rfl, hs'⟩
                    exact (fail_terminal_yields depth hs' (.tuple #[.atom "timeout", from_])).bind
                      fun _ hfin => .ok hfin
                  | cons _ _ => cases hres
              · by_cases hok : s = "ok"
                · subst hok
                  cases r1 with
                  | nil => cases hres
                  | cons to_ r2 =>
                    cases r2 with
                    | nil => cases hres
                    | cons dref r3 =>
                      cases r3 with
                      | nil => cases hres
                      | cons ns r4 =>
                        cases r4 with
                        | nil =>
                          rcases hres with ⟨e', t', rfl, hs'⟩
                          exact run_tls_upgrade_yields depth hs' (.inr rfl) pair_record from_ to_ dref
                        | cons _ _ => cases hres
                · simp [BudgetReturn, hexp, hok] at hres
            | _ => cases hres
        | _ => cases hres
    · exact .ok hs.toValid
  · exact .ok hs.toValid

private theorem neq_nil_bool (t : Term) :
    Erlang.erlang.«/=/2» t (.atom "nil") = .ok Term.true ∨
    Erlang.erlang.«/=/2» t (.atom "nil") = .ok Term.false := by
  by_cases h : t = .atom "nil"
  · subst h; right; rfl
  · left
    unfold Erlang.erlang.«/=/2»
    simp [h, Term.true]

/-- The stub transport ignores monitor messages. -/
private theorem direct_handle_msg_down (r p q sock : Term) :
    Elixir.Cordial.LockdownConnLawDirectTransport.«handle_msg/2»
      (.tuple #[.atom "DOWN", r, .atom "process", p, q]) sock = .ok (.atom "ignore") := by
  unfold Elixir.Cordial.LockdownConnLawDirectTransport.«handle_msg/2»
  rfl

/-- A two-test Core guard yields whatever both of its branches yield. -/
private theorem guard_and2_yields {ret thr : Term → Prop}
    {a b : Except Exception Term} {yes no : Unit → Result Term}
    (ha : a = .ok Term.true ∨ a = .ok Term.false)
    (hb : b = .ok Term.true ∨ b = .ok Term.false)
    (hyes : Result.Yields connAllowed [1] ret thr (yes ()))
    (hno : Result.Yields connAllowed [1] ret thr (no ())) :
    Result.Yields connAllowed [1] ret thr
      (Lynx.Result.guard
        (do
          let g1 ← Result.ofExcept a
          let g2 ← Result.ofExcept b
          Result.ofExcept (Erlang.erlang.«and/2» g1 g2))
        yes no) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [ha, hb, Term.true, Term.false, Result.ofExcept_ok, Result.ok_bind,
      Erlang.erlang.«and/2», Result.guard_eq, Result.tryWith_ok] <;>
    first | exact hyes | exact hno

private theorem handle_message_yields (depth : Nat) {entries sock buf mach timers}
    (hs : ValidStateAt entries sock buf mach timers) (msg : Term) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_message/2» (lawDispatch depth)
        (.map entries) msg) := by
  unfold Elixir.Cordial.Server.LockdownConn.«handle_message/2»
  cases msg with
  | map mEntries =>
    dsimp only
    refine (step_and_execute_yields depth hs (.tuple #[.atom "frame", .map mEntries])).bind fun res hres => ?_
    cases res with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases hres
      | cons tag r1 =>
        cases tag with
        | atom s =>
          by_cases hok : s = "ok"
          · subst hok
            cases r1 with
            | nil => cases hres
            | cons ns r2 =>
              cases r2 with
              | nil => exact rearm_or_close_yields depth hres
              | cons _ _ => cases hres
          · by_cases hcl : s = "closed"
            · subst hcl
              cases r1 with
              | nil => cases hres
              | cons ns r2 =>
                cases r2 with
                | nil => exact .ok hres
                | cons _ _ => cases hres
            · by_cases hup : s = "upgrade_tls"
              · subst hup
                cases r1 with
                | nil => cases hres
                | cons pr r2 =>
                  cases r2 with
                  | nil => cases hres
                  | cons ns r3 =>
                    cases r3 with
                    | nil => exact .ok ⟨hres, continue_actionDelivers _⟩
                    | cons _ _ => cases hres
              · simp [ExecReturn, hok, hcl, hup] at hres
        | _ => cases hres
    | _ => cases hres
  | _ =>
    dsimp only
    simp only [Elixir.Cordial.Error.«new/2»]
    exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres

private theorem handle_info_yields (depth : Nat) (msg state : Term)
    (hs : ValidState state)
    (hrecv : connAllowed.receives [1] msg) :
    Result.Yields connAllowed [1]
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«handle_info/2» (lawDispatch depth) msg state) := by
  have hlock : LockdownReceived msg := by
    intro frame hmsg
    rcases hrecv with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨_, _, _, _, _, _, same, _⟩ | each
    · rw [hmsg] at same; simp at same
    · rw [hmsg] at same; simp at same
    · rw [hmsg] at same; simp at same
    · exact each 0 LockdownReceived rfl rfl frame hmsg
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  have hkeys_t :
      Term.getMapKeys [.atom "__struct__", .atom "timers"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", timers] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_timers, Option.bind_some, Option.getD_some]
  have hkeys_s :
      Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkeys_st :
      Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", sock,
          .atom "Elixir.Cordial.LockdownConnLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, hs.h_transport, Option.bind_some, Option.getD_some]
  have hcs : buf = .atom "nil" := hs.valid_cstate
  subst hcs
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, hmach, hm⟩
  have hkeys_d :
      Term.getMapKeys [.atom "__struct__", .atom "codec", .atom "codec_state", .atom "machine"]
        (.map entries) =
        [.atom "Elixir.Cordial.Server.LockdownConn", .atom "Elixir.Cordial.Test.TupleCodec",
          .atom "nil", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_codec, hs.h_cstate, hs.h_mach, hmach, Option.bind_some,
      Option.getD_some]
  have hkeys_p :
      Term.getMapKeys [.atom "__struct__", .atom "pending"] (.map mEntries) =
        [.atom "Elixir.Cordial.Machine.Lockdown", pend] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_pend, Option.bind_some, Option.getD_some]
  have hup_cs := update_of_lookup hs.h_cstate (newV := .atom "nil")
  have hs_cs := hs.update_cstate (cs' := .atom "nil") rfl
  have handleTupleData : ∀ payload,
      Result.Yields connAllowed [1]
        (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
        (GenServer.InfoReturn ValidState (connAllowed.receives [1]))
        (Elixir.Cordial.Server.LockdownConn.«handle_transport_data/2» (lawDispatch depth)
          (.map entries) (.tuple #[.atom "tuple_frame", payload])) := by
    intro payload
    have hne_empty : Erlang.erlang.«==/2» (.tuple #[.atom "tuple_frame", payload])
        (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) = .ok Term.false := by
      have hlt : Term.compare (Term.fuel (.tuple #[.atom "tuple_frame", payload])
          (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)))
          (.tuple #[.atom "tuple_frame", payload])
          (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) = .lt := by
        rw [Term.compare_step]; rfl
      unfold Erlang.erlang.«==/2»
      simp [hlt, Term.false]
    unfold Elixir.Cordial.Server.LockdownConn.«handle_transport_data/2»
    dsimp only
    simp only [hkeys_d, hkeys_p, hne_empty, Result.ofExcept_ok, Result.ok_bind, Term.false]
    by_cases hp : pend = .atom "nil"
    · subst hp
      have heq_nil : Erlang.erlang.«==/2» (.atom "nil") (.atom "nil") = .ok Term.true := by
        unfold Erlang.erlang.«==/2»; simp [Term.true]
      simp only [heq_nil, Result.ofExcept_ok, Result.ok_bind, Term.true,
        Elixir.Cordial.Error.«new/2»]
      exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
    · have heq_nil : Erlang.erlang.«==/2» pend (.atom "nil") = .ok Term.false := by
        unfold Erlang.erlang.«==/2»; simp [hp, Term.false]
      simp only [heq_nil, Result.ofExcept_ok, Result.ok_bind, Term.false]
      rw [apply_decode]
      simp only [Elixir.Cordial.Test.TupleCodec.«decode/2», Result.ofExcept_ok, Result.ok_bind,
        pure, Except.pure, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
        Term.true, hup_cs]
      rw [apply_buffered]
      simp only [Elixir.Cordial.Test.TupleCodec.«buffered?/1», Result.ofExcept_ok,
        Result.ok_bind, pure, Except.pure, Term.isMember]
      exact handle_message_yields depth hs_cs payload
  unfold Elixir.Cordial.Server.LockdownConn.«handle_info/2»
  dsimp only
  -- Clause 1: {:request_timeout, from}
  split
  · rename_i tFrom
    simp only [hkeys_t]
    rcases pop_timer_preserves (from_ := tFrom) hs.valid_timers with herr | ⟨_ref, rem, hok, hvrem⟩
    · simp only [herr, Result.ofExcept_ok, Result.ok_bind, pure]
      exact .ok hs.toValid
    · have hup := update_of_lookup hs.h_timers (newV := rem)
      have hs' := hs.update_timers hvrem
      simp only [hok, Result.ofExcept_ok, Result.ok_bind, Erlang.erlang.«is_map/1»,
        Result.guard_eq, Result.tryWith_ok, Term.true, hup]
      refine (step_and_execute_yields depth hs' (.tuple #[.atom "timeout", tFrom])).bind fun res hres => ?_
      cases res with
      | tuple arr =>
        rcases arr with ⟨xs⟩
        cases xs with
        | nil => cases hres
        | cons tag r1 =>
          cases tag with
          | atom s =>
            by_cases hok : s = "ok"
            · subst hok
              cases r1 with
              | nil => cases hres
              | cons ns r2 =>
                cases r2 with
                | nil => exact .ok hres
                | cons _ _ => cases hres
            · by_cases hcl : s = "closed"
              · subst hcl
                cases r1 with
                | nil => cases hres
                | cons ns r2 =>
                  cases r2 with
                  | nil => exact .ok hres
                  | cons _ _ => cases hres
              · by_cases hup : s = "upgrade_tls"
                · subst hup
                  cases r1 with
                  | nil => cases hres
                  | cons pr r2 =>
                    cases r2 with
                    | nil => cases hres
                    | cons ns r3 =>
                      cases r3 with
                      | nil => exact .ok ⟨hres, continue_actionDelivers _⟩
                      | cons _ _ => cases hres
                · simp [ExecReturn, hok, hcl, hup] at hres
          | _ => cases hres
      | _ => cases hres
  · -- Clause 2: the owner's :DOWN. The law starts the conn without an
    -- `:owner`, so its guard never holds.
    have hkeys_own :
        Term.getMapKeys [.atom "__struct__", .atom "owner_mon"] (.map entries) =
          [.atom "Elixir.Cordial.Server.LockdownConn", .atom "nil"] := by
      simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.pure_def, hs.h_struct, hs.h_owner_mon, Option.bind_some, Option.getD_some]
    split
    · simp only [hkeys_own]
      refine guard_and2_yields (exact_eq_bool _ _) (neq_nil_bool _) ?_ ?_
      · have hup := update_of_lookup (newV := .atom "nil") hs.h_owner_mon
        simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true, hup,
          Result.ofExcept_ok, Result.ok_bind, pure]
        exact .ok hs.update_owner_mon_nil.toValid
      · -- The :DOWN falls through to the opener's clause (no opener is
        -- monitored either) and then to the socket clauses, which ignore it.
        rcases hs.valid_sock with rfl | rfl | rfl
        · have hkeys_oms :
              Term.getMapKeys [.atom "__struct__", .atom "opener_mon", .atom "socket"]
                (.map entries) =
                [.atom "Elixir.Cordial.Server.LockdownConn", .atom "nil", .atom "nil"] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
              Option.pure_def, hs.h_struct, hs.h_opener_mon, hs.h_sock, Option.bind_some,
              Option.getD_some]
          simp only [hkeys_s, hkeys_oms]
          refine guard_and2_yields (exact_eq_bool _ _) (neq_nil_bool _) ?_ (.ok hs.toValid)
          have hup := update_of_lookup (newV := .atom "nil") hs.h_opener_mon
          simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Term.true,
            hup, Result.ofExcept_ok, Result.ok_bind, pure]
          exact .ok hs.update_opener_mon_nil.toValid
        · have hkeys_oms :
              Term.getMapKeys [.atom "__struct__", .atom "opener_mon", .atom "socket"]
                (.map entries) =
                [.atom "Elixir.Cordial.Server.LockdownConn", .atom "nil", .atom "plain_sock"] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
              Option.pure_def, hs.h_struct, hs.h_opener_mon, hs.h_sock, Option.bind_some,
              Option.getD_some]
          simp only [hkeys_s, hkeys_oms, hkeys_st]
          rw [apply_handle_msg, direct_handle_msg_down]
          exact .ok hs.toValid
        · have hkeys_oms :
              Term.getMapKeys [.atom "__struct__", .atom "opener_mon", .atom "socket"]
                (.map entries) =
                [.atom "Elixir.Cordial.Server.LockdownConn", .atom "nil", .atom "tls_sock"] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
              Option.pure_def, hs.h_struct, hs.h_opener_mon, hs.h_sock, Option.bind_some,
              Option.getD_some]
          simp only [hkeys_s, hkeys_oms, hkeys_st]
          rw [apply_handle_msg, direct_handle_msg_down]
          exact .ok hs.toValid
    · -- Clauses 3-5: a message that is not a :DOWN cannot match the opener's
      -- clause either, so before attach (socket == nil) it is ignored, else it
      -- goes to transport.handle_msg
      rcases hs.valid_sock with rfl | rfl | rfl
      · simp only [hkeys_s]
        exact .ok hs.toValid
      · simp only [hkeys_s]
        split
        · rename_i hc; simp at hc
        simp only [hkeys_st]
        rw [apply_handle_msg]
        simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«handle_msg/2»]
        split
        · obtain ⟨payload, rfl⟩ := hlock _ rfl
          simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact handleTupleData payload
        · exfalso; simp_all
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs (.atom "closed")).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs (.atom "closed")).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact .ok hs.toValid
      · simp only [hkeys_s]
        split
        · rename_i hc; simp at hc
        simp only [hkeys_st]
        rw [apply_handle_msg]
        simp only [Elixir.Cordial.LockdownConnLawDirectTransport.«handle_msg/2»]
        split
        · exfalso; simp_all
        · obtain ⟨payload, rfl⟩ := hlock _ rfl
          simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact handleTupleData payload
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs (.atom "closed")).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs (.atom "closed")).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact (fail_terminal_yields depth hs _).bind fun _ hres => .ok hres
        · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
          exact .ok hs.toValid

private theorem terminate_publishes (depth : Nat) (reason state : Term) :
    Result.Publishes connAllowed [1] none
      (Elixir.Cordial.Server.LockdownConn.«terminate/2» (lawDispatch depth) reason state) := by
  have cancelAllPub : ∀ timers,
      Result.Publishes connAllowed [1] none
        (Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1» (lawDispatch depth) timers) := by
    intro timers
    induction timers with
    | nil =>
      unfold Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1»
      exact .ok
    | cons hd tl _ ih =>
      unfold Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1»
      cases hd with
      | tuple arr =>
        rcases arr with ⟨xs⟩
        cases xs with
        | nil => exact .error
        | cons _ r1 =>
          cases r1 with
          | nil => exact .error
          | cons ref r2 =>
            cases r2 with
            | nil =>
              exact (cancel_timer_ref_yields (throwing := fun _ => True) depth ref).publishes.bind fun _ => ih
            | cons _ _ => exact .error
      | _ => exact .error
    | _ =>
      unfold Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1»
      exact .error
  have replyClosedQueuePub : ∀ q reply,
      Result.Publishes connAllowed [1] none
        (Elixir.Cordial.Server.LockdownConn.«reply_closed_queue/2» (lawDispatch depth) q reply) := by
    intro q reply
    induction q with
    | nil =>
      unfold Elixir.Cordial.Server.LockdownConn.«reply_closed_queue/2»
      exact .ok
    | cons hd tl _ ih =>
      unfold Elixir.Cordial.Server.LockdownConn.«reply_closed_queue/2»
      cases hd with
      | tuple arr =>
        rcases arr with ⟨xs⟩
        cases xs with
        | nil => exact .error
        | cons from_ r1 =>
          cases r1 with
          | nil => exact .error
          | cons _ r2 =>
            cases r2 with
            | nil =>
              unfold Elixir.GenServer.«reply/2»
              exact (GenServer.respondRecorded_yields (throwing := fun _ => True) (lawDispatch depth)
                (by simp [lawDispatch]) from_ reply fun _ _ _ _ => reply_allowed _ _).publishes.bind fun _ => ih
            | cons _ _ => exact .error
      | _ => exact .error
    | _ =>
      unfold Elixir.Cordial.Server.LockdownConn.«reply_closed_queue/2»
      exact .error
  have replyClosedWaitersPub : ∀ m,
      Result.Publishes connAllowed [1] none
        (Elixir.Cordial.Server.LockdownConn.«reply_closed_to_waiters/1» (lawDispatch depth) m) := by
    intro m
    unfold Elixir.Cordial.Server.LockdownConn.«reply_closed_to_waiters/1»
    dsimp only
    split
    · rename_i pend q _
      refine (Result.Publishes.ofExcept _).bind fun _err => ?_
      simp only [pure, Result.ok_bind]
      refine Result.Publishes.bind' ?_ fun _ => replyClosedQueuePub q _
      split
      · unfold Elixir.GenServer.«reply/2»
        exact (GenServer.respondRecorded_yields (throwing := fun _ => True) (lawDispatch depth)
          (by simp [lawDispatch]) _ _ fun _ _ _ _ => reply_allowed _ _).publishes
      · exact .ok
      · exact .error
    · exact .error
  have clause2Pub : ∀ mach sock timers trans,
      Result.Publishes connAllowed [1] none
        (match Term.getMapKeys [Term.atom "__struct__"] mach with
         | [Term.atom "Elixir.Cordial.Machine.Lockdown"] => do
           let _ ← Elixir.Cordial.Server.LockdownConn.«cancel_all_timers/1» (lawDispatch depth) timers
           let r ← Result.ofExcept (Erlang.erlang.«apply/3» (lawDispatch depth) trans (Term.atom "close") (Term.list [sock]))
           match r with
           | Term.atom "ok" => do
             let _ ← Elixir.Cordial.Server.LockdownConn.«reply_closed_to_waiters/1» (lawDispatch depth) mach
             pure (Term.atom "ok")
           | other => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", other]))
         | _ => Result.error (Exception.error (Term.atom "function_clause"))) := by
    intro mach sock timers trans
    split
    · refine (cancelAllPub timers).bind fun _ => ?_
      refine (Result.Publishes.ofExcept _).bind fun res => ?_
      cases res with
      | atom s =>
        by_cases h : s = "ok"
        · subst h
          exact (replyClosedWaitersPub mach).bind fun _ => .ok
        · simp [h]; exact .error
      | _ => exact .error
    · exact .error
  unfold Elixir.Cordial.Server.LockdownConn.«terminate/2»
  dsimp only
  split
  · rename_i mach timers _
    split
    · exact (cancelAllPub timers).bind fun _ => (replyClosedWaitersPub mach).bind fun _ => .ok
    · split
      · rename_i mach2 sock2 timers2 trans2 _
        exact clause2Pub mach2 sock2 timers2 trans2
      · exact .error
  · split
    · rename_i mach sock timers trans _
      exact clause2Pub mach sock timers trans
    · exact .error

/-- The law's invariant holds of every `ValidState`. -/
theorem valid_state_implies_invariant {state : Term} (hs : ValidState state) :
    Elixir.Cordial.LockdownConnUnboundedLawsTest.«lockdown_conn_unbounded_invariants:invariants:conn/2»
      state .nil = .ok Term.true := by
  rcases hs with ⟨entries, sock, buf, mach, timers, rfl, hs⟩
  rcases hs.valid_mach with ⟨mEntries, phase, sid, ssl, pend, q, rfl, hm⟩
  have hmach_key := mapLookup_getMapKeys hs.h_mach
  have hphase_key := mapLookup_getMapKeys hm.h_phase
  have hsid_key := mapLookup_getMapKeys hm.h_sid
  have hpend_key := mapLookup_getMapKeys hm.h_pend
  have hq_key := mapLookup_getMapKeys hm.h_q
  have hc1 :
      Lynx.Except.orElse (Erlang.erlang.«/=/2» phase (.atom "session_active"))
        (Erlang.erlang.«/=/2» sid (.atom "nil")) = .ok Term.true := by
    by_cases hp : phase = .atom "session_active"
    · have hsid := hm.session_has_id hp
      subst hp
      simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», hsid, Term.true, Term.false]
    · simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», hp, Term.true]
  have hc2 :
      Lynx.Except.orElse (Erlang.erlang.«/=/2» pend (.atom "nil"))
        (Erlang.erlang.«==/2» q .nil) = .ok Term.true := by
    by_cases hp : pend = .atom "nil"
    · have hq := hm.idle_empty_queue hp
      subst hp hq
      simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», Term.true, Term.false]
    · simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», hp, Term.true]
  unfold Elixir.Cordial.LockdownConnUnboundedLawsTest.«lockdown_conn_unbounded_invariants:invariants:conn/2»
  unfold Elixir.Cordial.LockdownConnUnboundedLawsTest.«conn_invariant?/1»
  dsimp only
  simp only [hmach_key, hphase_key, hsid_key, hpend_key, hq_key,
    Lynx.Except.andAlso, pure, Except.pure, Except.bind, bind, hc1, hc2, Term.true]
  by_cases hp : phase = .atom "upgrading_tls"
  · obtain ⟨_, from_, hpend⟩ := hm.upgrading_invariants hp
    subst hp hpend
    simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», Term.false]
  · simp [Lynx.Except.orElse, Erlang.erlang.«/=/2», hp, Term.true]

/-- Initial `LockdownConn.init/1` establishes `ValidState` on the law's server argument. -/
theorem lockdown_conn_init (depth : Nat) :
    Result.Yields connAllowed [1]
      (GenServer.InitReturn ValidState (connAllowed.receives [1]))
      (GenServer.InitReturn ValidState (connAllowed.receives [1]))
      (Elixir.Cordial.Server.LockdownConn.«init/1» (lawDispatch depth)
        (Term.list
          [Term.tuple #[Term.atom "transport", Term.atom "Elixir.Cordial.LockdownConnLawDirectTransport"],
            Term.tuple #[Term.atom "codec", Term.atom "Elixir.Cordial.Test.TupleCodec"]])) := by
  have hinit :
      Elixir.Cordial.Server.LockdownConn.«init/1» (lawDispatch depth)
        (Term.list
          [Term.tuple #[Term.atom "transport", Term.atom "Elixir.Cordial.LockdownConnLawDirectTransport"],
            Term.tuple #[Term.atom "codec", Term.atom "Elixir.Cordial.Test.TupleCodec"]]) =
      Result.ok (Term.tuple #[Term.atom "ok",
        Term.map
          [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Server.LockdownConn"),
            (Term.atom "transport", Term.atom "Elixir.Cordial.LockdownConnLawDirectTransport"),
            (Term.atom "codec", Term.atom "Elixir.Cordial.Test.TupleCodec"),
            (Term.atom "socket", Term.atom "nil"),
            (Term.atom "codec_state", Term.atom "nil"),
            (Term.atom "machine",
              Term.map
                [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Machine.Lockdown"),
                  (Term.atom "pending", Term.atom "nil"),
                  (Term.atom "phase", Term.atom "connected"),
                  (Term.atom "queue", Term.nil),
                  (Term.atom "session_id", Term.atom "nil"),
                  (Term.atom "ssl_enabled?", Term.atom "false")]),
            (Term.atom "timers", Term.nil),
            (Term.atom "meta", Term.atom "nil"),
            (Term.atom "opener_mon", Term.atom "nil"),
            (Term.atom "owner_mon", Term.atom "nil")]]) := by
    cases depth <;> rfl
  rw [hinit]
  let initMachEntries : List (Term × Term) :=
    [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Machine.Lockdown"),
      (Term.atom "pending", Term.atom "nil"),
      (Term.atom "phase", Term.atom "connected"),
      (Term.atom "queue", Term.nil),
      (Term.atom "session_id", Term.atom "nil"),
      (Term.atom "ssl_enabled?", Term.atom "false")]
  refine .ok ⟨_, .atom "nil", .atom "nil", .map initMachEntries, .nil, rfl, {
    h_struct := rfl
    h_transport := rfl
    h_codec := rfl
    h_sock := rfl
    h_cstate := rfl
    h_mach := rfl
    h_timers := rfl
    h_meta := ⟨_, rfl⟩
    h_opener_mon := rfl
    h_owner_mon := rfl
    valid_sock := .inl rfl
    valid_cstate := rfl
    valid_mach := ⟨initMachEntries, .atom "connected", .atom "nil", .atom "false", .atom "nil", .nil, rfl, {
      h_struct := rfl
      h_phase := rfl
      h_sid := rfl
      h_ssl := rfl
      h_pend := rfl
      h_q := rfl
      session_has_id := fun h => by simp at h
      upgrading_invariants := fun h => by simp at h
      closed_idle := fun h => by simp at h
      idle_empty_queue := fun _ => rfl
      valid_pend := trivial
      valid_q := trivial
    }⟩
    valid_timers := trivial
  }⟩

/-- `LockdownConn`'s callbacks keep `ValidState` and satisfy `connAllowed`. -/
theorem lockdown_conn_keeps (depth : Nat) :
    GenServer.Keeps connAllowed [1]
      { «init/1» := some fun arg => Elixir.Cordial.Server.LockdownConn.«init/1» (lawDispatch depth) arg,
        «handle_call/3» := some fun req caller st =>
          Elixir.Cordial.Server.LockdownConn.«handle_call/3» (lawDispatch depth) req caller st,
        «handle_info/2» := some fun msg st =>
          Elixir.Cordial.Server.LockdownConn.«handle_info/2» (lawDispatch depth) msg st,
        «handle_continue/2» := some fun cont st =>
          Elixir.Cordial.Server.LockdownConn.«handle_continue/2» (lawDispatch depth) cont st,
        «terminate/2» := some fun reason st =>
          Elixir.Cordial.Server.LockdownConn.«terminate/2» (lawDispatch depth) reason st }
      ValidState where
  allowed _ hs := serversOk_self (index := 0) rfl hs
  replies := serversAllowed_replies (index := 0) rfl
  call _ found req caller st hs _ := by
    cases found
    exact handle_call_yields depth req caller st hs
  info _ found msg st hs hrecv := by
    cases found
    exact handle_info_yields depth msg st hs hrecv
  continued _ found cont st hs := by
    cases found
    exact handle_continue_yields depth cont st hs
  terminate _ found reason st := by
    cases found
    exact terminate_publishes depth reason st

/-- `LockdownConnUnboundedClient.turn/1` publishes only messages allowed by `connAllowed`. -/
theorem client_turn_publishes {self : PID} (d : Dispatcher) (state : Term) :
    Result.Publishes connAllowed self none (Elixir.Cordial.LockdownConnUnboundedClient.«turn/1» d state) := by
  unfold Elixir.Cordial.LockdownConnUnboundedClient.«turn/1»
  unfold Elixir.Lynx.Client.«__choices__/1» Client.choices Client.choose
  dsimp only [Elixir.Cordial.LockdownConnUnboundedClient.lynx_literal_3nu6n2gj, Term.list]
  refine Result.Publishes.bind' (Result.Publishes.request
    (fun _ states => by cases states)
    (fun _ _ sent => by cases sent)
    (fun _ _ same => by cases same)
    fun choice => ?_) fun idx => ?_
  · dsimp only [Result.bind, bind]
    split
    · exact .ok
    · exact .error
  · split
    · -- 0: attach
      unfold Elixir.Cordial.Server.LockdownConn.«attach/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 1: query_type
      unfold Elixir.Cordial.Server.LockdownConn.«query_type/2»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 2: get_value
      have hgv :
          Elixir.Cordial.Server.LockdownConn.«get_value/3» d state
            (Term.list
              [Term.tuple #[Term.atom "domain", Term.atom "nil"],
                Term.tuple #[Term.atom "key",
                  Term.bitstring ⟨#[68, 101, 118, 105, 99, 101, 78, 97, 109, 101]⟩ 0
                    (Term.Bitstring.valid_aligned _)]])
            (Term.atom "infinity") =
          Elixir.GenServer.«call/3» d state
            (Term.tuple #[Term.atom "request",
              Term.tuple #[Term.atom "get_value", Term.atom "nil",
                Term.bitstring ⟨#[68, 101, 118, 105, 99, 101, 78, 97, 109, 101]⟩ 0
                  (Term.Bitstring.valid_aligned _)],
              Term.atom "infinity"])
            (Term.atom "infinity") := rfl
      rw [hgv]
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 3: pair
      unfold Elixir.Cordial.Server.LockdownConn.«pair/3»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 4: validate_pair
      unfold Elixir.Cordial.Server.LockdownConn.«validate_pair/3»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 5: unpair
      unfold Elixir.Cordial.Server.LockdownConn.«unpair/3»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 6: start_session_ssl
      unfold Elixir.Cordial.Server.LockdownConn.«start_session/5»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 7: start_session_fail_tls
      unfold Elixir.Cordial.Server.LockdownConn.«start_session/5»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 8: start_service
      unfold Elixir.Cordial.Server.LockdownConn.«start_service/3»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 9: stop_session
      unfold Elixir.Cordial.Server.LockdownConn.«stop_session/2»
        Elixir.Cordial.Server.LockdownConn.«call_protocol/3»
      exact (GenServer.elixirCall_publishes _ _ _ _ fun _ _ _ _ => call_allowed _ _).bind' fun _ => .ok
    · -- 10: peer_start_session_ssl
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by
          simp [Elixir.Cordial.LockdownConnUnboundedClient.lynx_literal_ywx2wu34] at h
          exact ⟨_, h.symm⟩).publishes.bind' fun _ => .ok
    · -- 11: peer_start_session_plain
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by
          simp [Elixir.Cordial.LockdownConnUnboundedClient.lynx_literal_zestl4cz] at h
          exact ⟨_, h.symm⟩).publishes.bind' fun _ => .ok
    · -- 12: peer_start_service
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by simp at h; exact ⟨_, h.symm⟩).publishes.bind' fun _ => .ok
    · -- 13: peer_ok_map
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by simp at h; exact ⟨_, h.symm⟩).publishes.bind' fun _ => .ok
    · -- 14: peer_error_map
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by simp at h; exact ⟨_, h.symm⟩).publishes.bind' fun _ => .ok
    · -- 15: peer_closed
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by simp at h).publishes.bind' fun _ => .ok
    · -- 16: peer_transport_error
      refine (GenServer.send_yields (throwing := fun _ => True) _ _ _ fun _ =>
        serversAllowed_single fun _ h => by simp at h).publishes.bind' fun _ => .ok
    · -- 17: crash
      exact .ok
    · -- default
      exact .error

end LockdownConnUnboundedProofs

