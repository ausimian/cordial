module

public import Lynx
public import Lynx.Servers.Unbounded
public import Erlang.program
public import Elixir.Cordial.Wire.NullFrame
public import Elixir.Cordial.Wire.Buffer
public import Elixir.Cordial.Machine.Syslog
public import Elixir.Cordial.Server.Syslog
public import Elixir.Cordial.SyslogServerLawDirectTransport
public import Elixir.Cordial.SyslogServerUnboundedClient
public import Elixir.Cordial.SyslogServerUnboundedLawsTest

@[expose] public section

/-!
Inductive, Lean-kernel-verified proof that `Cordial.Server.Syslog` preserves
its core invariants (`valid_active?`, closed implies nil socket / unarmed /
empty queue, draining implies nil socket / unarmed / passive / non-empty queue,
nil socket implies unarmed, armed implies open / non-nil socket / empty queue)
for ANY number of clients, ANY number of turns, and ANY call depth
(`bound: :infinity`) via `Lynx.Servers.invariably_of_receives_single`.
-/

namespace SyslogServerUnboundedProofs

open Lynx Lynx.Concurrent Lynx.Servers

-- ---------------------------------------------------------------------------
-- 1. Pure machine, buffer & server invariants
-- ---------------------------------------------------------------------------

/-- Byte-aligned Erlang/Elixir binary term from a byte list. -/
def bin (bs : List UInt8) : Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

/-- Valid normalized `:active` mode in `Machine.Syslog` (`true | false | :once | pos_integer`). -/
def ValidActive : Term → Prop
  | .atom "true" => True
  | .atom "false" => True
  | .atom "once" => True
  | .integer n => n > 0
  | _ => False

/-- Valid boolean atom (`true` or `false`). -/
def ValidBool (t : Term) : Prop :=
  t = .atom "true" ∨ t = .atom "false"

/-- Valid phase (`:open`, `{:draining, err}`, or `:closed`). -/
def ValidPhase (t : Term) : Prop :=
  t = .atom "open" ∨ t = .atom "closed" ∨ ∃ err, t = .tuple #[.atom "draining", err]

/-- Proper Erlang/Elixir list. -/
def ValidList : Term → Prop
  | .nil => True
  | .cons _ tl => ValidList tl
  | _ => False

/-- Valid `%Cordial.Wire.Buffer{format: :null, data: binary, max_frame_size: non_neg_integer}`. -/
def ValidBuffer (buf : Term) : Prop :=
  ∃ (entries : List (Term × Term)) (bs : List UInt8) (max : Nat),
    buf = .map entries ∧
    Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Wire.Buffer") ∧
    Term.mapLookup entries (.atom "format") = some (.atom "null") ∧
    Term.mapLookup entries (.atom "data") = some (bin bs) ∧
    Term.mapLookup entries (.atom "max_frame_size") = some (.integer max)

/-- Field-level inductive invariant on `%Cordial.Machine.Syslog{}`. -/
structure ValidMachineAt (entries : List (Term × Term))
    (phase active armed buf q : Term) : Prop where
  h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Machine.Syslog")
  h_phase : Term.mapLookup entries (.atom "phase") = some phase
  h_active : Term.mapLookup entries (.atom "active") = some active
  h_armed : Term.mapLookup entries (.atom "socket_armed?") = some armed
  h_buf : Term.mapLookup entries (.atom "buffer") = some buf
  h_q : Term.mapLookup entries (.atom "queue") = some q
  valid_phase : ValidPhase phase
  valid_active : ValidActive active
  valid_armed : ValidBool armed
  valid_buf : ValidBuffer buf
  valid_q : ValidList q
  closed_invariants : phase = .atom "closed" → armed = .atom "false" ∧ q = .nil
  draining_invariants : ∀ err, phase = .tuple #[.atom "draining", err] →
    armed = .atom "false" ∧ active = .atom "false" ∧ ∃ hd tl, q = .cons hd tl
  armed_invariants : armed = .atom "true" → phase = .atom "open" ∧ q = .nil

/-- Field-level inductive invariant on `%Cordial.Server.Syslog{}`. -/
structure ValidStateAt (entries : List (Term × Term))
    (sock into intoMon tag : Term)
    (mEntries : List (Term × Term)) (phase active armed buf q : Term) : Prop where
  h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog")
  h_transport :
    Term.mapLookup entries (.atom "transport") =
      some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport")
  h_sock : Term.mapLookup entries (.atom "socket") = some sock
  h_into : Term.mapLookup entries (.atom "into") = some into
  h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon
  h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener
  h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon
  h_tag : Term.mapLookup entries (.atom "tag") = some tag
  h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries)
  valid_mach : ValidMachineAt mEntries phase active armed buf q
  closed_nil_sock : phase = .atom "closed" → sock = .atom "nil"
  draining_nil_sock : ∀ err, phase = .tuple #[.atom "draining", err] → sock = .atom "nil"
  nil_sock_unarmed : sock = .atom "nil" → armed = .atom "false"
  open_nil_sock_empty_queue : phase = .atom "open" → sock = .atom "nil" → q = .nil

/-- Inductive invariant on `%Cordial.Server.Syslog{}`. -/
def ValidState (s : Term) : Prop :=
  ∃ entries sock into intoMon tag mEntries phase active armed buf q,
    s = .map entries ∧
    ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q

/-- Message predicate for `invariably_of_receives_single`: every message is allowed. -/
def SyslogReceived (_msg : Term) : Prop := True

/-- Allowed specification for the single `Server.Syslog` server. -/
abbrev syslogAllowed : Allowed := serversAllowed [ValidState] [SyslogReceived]

/-- Actions emitted in `:open` transitions (`:deliver`, `:notify_passive`, `:pull_socket`). -/
def OpenAction : Term → Prop
  | .tuple ⟨[.atom "deliver", _]⟩ => True
  | .atom "notify_passive" => True
  | .atom "pull_socket" => True
  | _ => False

/-- Proper list of non-closing actions. -/
def OpenActions : Term → Prop
  | .nil => True
  | .cons a rest => OpenAction a ∧ OpenActions rest
  | _ => False

/-- Delivery actions emitted by `drain_entries/3` (`:deliver` or `:notify_passive`; never `:pull_socket`). -/
inductive DeliveryAction : Term → Prop where
  | deliver (entry : Term) : DeliveryAction (.tuple #[.atom "deliver", entry])
  | passive : DeliveryAction (.atom "notify_passive")

/-- Proper list of delivery actions. -/
inductive DeliveryActions : Term → Prop where
  | nil : DeliveryActions .nil
  | cons {a rest : Term} : DeliveryAction a → DeliveryActions rest → DeliveryActions (.cons a rest)

/-- Proper list of zero or more delivery actions terminated by `[{:notify_error, err}, :close]`. -/
inductive ClosingErrorActions : Term → Prop where
  | terminal (err : Term) :
      ClosingErrorActions (.cons (.tuple #[.atom "notify_error", err]) (.cons (.atom "close") .nil))
  | step {a rest : Term} :
      DeliveryAction a → ClosingErrorActions rest → ClosingErrorActions (.cons a rest)

/-- Proper list of zero or more delivery actions terminated by `[:close]`. -/
inductive DrainingCloseActions : Term → Prop where
  | close : DrainingCloseActions (.cons (.atom "close") .nil)
  | step {a rest : Term} :
      DeliveryAction a → DrainingCloseActions rest → DrainingCloseActions (.cons a rest)

/-- Proper list of zero or more delivery actions terminated by `[{:notify_error, err}]`. -/
inductive DrainingErrorActions : Term → Prop where
  | terminal (err : Term) :
      DrainingErrorActions (.cons (.tuple #[.atom "notify_error", err]) .nil)
  | step {a rest : Term} :
      DeliveryAction a → DrainingErrorActions rest → DrainingErrorActions (.cons a rest)

-- ---------------------------------------------------------------------------
-- 2. Map lookup / update & term helper lemmas
-- ---------------------------------------------------------------------------

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Term.true := rfl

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

private theorem exact_eq_bool (a b : Term) :
    Erlang.erlang.«=:=/2» a b = .ok Term.true ∨
    Erlang.erlang.«=:=/2» a b = .ok Term.false := by
  unfold Erlang.erlang.«=:=/2»
  cases h : Term.compareExact (Term.fuel a b) a b <;> simp [h, Term.true, Term.false]

private theorem neq_nil_bool (t : Term) :
    Erlang.erlang.«/=/2» t (.atom "nil") = .ok Term.true ∨
    Erlang.erlang.«/=/2» t (.atom "nil") = .ok Term.false := by
  by_cases h : t = .atom "nil"
  · subst h; right; rfl
  · left
    unfold Erlang.erlang.«/=/2»
    simp [h, Term.true]

private theorem ValidStateAt.toValid {entries sock into intoMon tag mEntries phase active armed buf q}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    ValidState (.map entries) :=
  ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩

private theorem ValidStateAt.update_into {entries sock into intoMon tag mEntries phase active armed buf q into' mon'}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    ValidStateAt (Term.mapPut (.atom "into_mon") mon' (Term.mapPut (.atom "into") into' entries))
      sock into' mon' tag mEntries phase active armed buf q where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_into := by simp [Term.mapLookup_mapPut]
  h_into_mon := mapLookup_put_same "into_mon" _ _
  h_opener := by
    rcases hs.h_opener with ⟨o, ho⟩
    exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
  h_opener_mon := by
    rcases hs.h_opener_mon with ⟨om, hom⟩
    exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  valid_mach := hs.valid_mach
  closed_nil_sock := hs.closed_nil_sock
  draining_nil_sock := hs.draining_nil_sock
  nil_sock_unarmed := hs.nil_sock_unarmed
  open_nil_sock_empty_queue := hs.open_nil_sock_empty_queue

private theorem ValidStateAt.update_into_mon {entries sock into intoMon tag mEntries phase active armed buf q mon'}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    ValidStateAt (Term.mapPut (.atom "into_mon") mon' entries)
      sock into mon' tag mEntries phase active armed buf q where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_into := by simp [Term.mapLookup_mapPut, hs.h_into]
  h_into_mon := mapLookup_put_same "into_mon" _ _
  h_opener := by
    rcases hs.h_opener with ⟨o, ho⟩
    exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
  h_opener_mon := by
    rcases hs.h_opener_mon with ⟨om, hom⟩
    exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  valid_mach := hs.valid_mach
  closed_nil_sock := hs.closed_nil_sock
  draining_nil_sock := hs.draining_nil_sock
  nil_sock_unarmed := hs.nil_sock_unarmed
  open_nil_sock_empty_queue := hs.open_nil_sock_empty_queue

private theorem ValidStateAt.clear_opener {entries sock into intoMon tag mEntries phase active armed buf q}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    ValidStateAt (Term.mapPut (.atom "opener_mon") (.atom "nil") (Term.mapPut (.atom "opener") (.atom "nil") entries))
      sock into intoMon tag mEntries phase active armed buf q where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_into := by simp [Term.mapLookup_mapPut, hs.h_into]
  h_into_mon := by simp [Term.mapLookup_mapPut, hs.h_into_mon]
  h_opener := ⟨.atom "nil", by simp [Term.mapLookup_mapPut]⟩
  h_opener_mon := ⟨.atom "nil", mapLookup_put_same "opener_mon" _ _⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  valid_mach := hs.valid_mach
  closed_nil_sock := hs.closed_nil_sock
  draining_nil_sock := hs.draining_nil_sock
  nil_sock_unarmed := hs.nil_sock_unarmed
  open_nil_sock_empty_queue := hs.open_nil_sock_empty_queue

private theorem ValidStateAt.update_sock_open {entries into intoMon tag mEntries active armed buf q sock'}
    (hs : ValidStateAt entries (.atom "nil") into intoMon tag mEntries (.atom "open") active armed buf q)
    (hnonil : sock' ≠ .atom "nil") :
    ValidStateAt (Term.mapPut (.atom "socket") sock' entries)
      sock' into intoMon tag mEntries (.atom "open") active armed buf q where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := mapLookup_put_same "socket" _ _
  h_into := by simp [Term.mapLookup_mapPut, hs.h_into]
  h_into_mon := by simp [Term.mapLookup_mapPut, hs.h_into_mon]
  h_opener := by
    rcases hs.h_opener with ⟨o, ho⟩
    exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
  h_opener_mon := by
    rcases hs.h_opener_mon with ⟨om, hom⟩
    exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := by simp [Term.mapLookup_mapPut, hs.h_mach]
  valid_mach := hs.valid_mach
  closed_nil_sock := fun h => by simp at h
  draining_nil_sock := fun _ h => by simp at h
  nil_sock_unarmed := fun h => absurd h hnonil
  open_nil_sock_empty_queue := fun _ h => absurd h hnonil

private theorem ValidStateAt.update_machine_open
    {entries sock into intoMon tag mEntries phase active armed buf q mEntries' active' armed' buf' q'}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q)
    (hm' : ValidMachineAt mEntries' (.atom "open") active' armed' buf' q')
    (hnil_arm : sock = .atom "nil" → armed' = .atom "false")
    (hnil_q : sock = .atom "nil" → q' = .nil) :
    ValidStateAt (Term.mapPut (.atom "machine") (.map mEntries') entries)
      sock into intoMon tag mEntries' (.atom "open") active' armed' buf' q' where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_into := by simp [Term.mapLookup_mapPut, hs.h_into]
  h_into_mon := by simp [Term.mapLookup_mapPut, hs.h_into_mon]
  h_opener := by
    rcases hs.h_opener with ⟨o, ho⟩
    exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
  h_opener_mon := by
    rcases hs.h_opener_mon with ⟨om, hom⟩
    exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := mapLookup_put_same "machine" _ _
  valid_mach := hm'
  closed_nil_sock := fun h => by simp at h
  draining_nil_sock := fun _ h => by simp at h
  nil_sock_unarmed := hnil_arm
  open_nil_sock_empty_queue := fun _ => hnil_q

private theorem ValidStateAt.update_machine_non_open_nil_sock
    {entries into intoMon tag mEntries phase active armed buf q mEntries' phase' active' buf' q'}
    (hs : ValidStateAt entries (.atom "nil") into intoMon tag mEntries phase active armed buf q)
    (hm' : ValidMachineAt mEntries' phase' active' (.atom "false") buf' q')
    (hnotopen : phase' ≠ .atom "open") :
    ValidStateAt (Term.mapPut (.atom "machine") (.map mEntries') entries)
      (.atom "nil") into intoMon tag mEntries' phase' active' (.atom "false") buf' q' where
  h_struct := by simp [Term.mapLookup_mapPut, hs.h_struct]
  h_transport := by simp [Term.mapLookup_mapPut, hs.h_transport]
  h_sock := by simp [Term.mapLookup_mapPut, hs.h_sock]
  h_into := by simp [Term.mapLookup_mapPut, hs.h_into]
  h_into_mon := by simp [Term.mapLookup_mapPut, hs.h_into_mon]
  h_opener := by
    rcases hs.h_opener with ⟨o, ho⟩
    exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
  h_opener_mon := by
    rcases hs.h_opener_mon with ⟨om, hom⟩
    exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
  h_tag := by simp [Term.mapLookup_mapPut, hs.h_tag]
  h_mach := mapLookup_put_same "machine" _ _
  valid_mach := hm'
  closed_nil_sock := fun _ => rfl
  draining_nil_sock := fun _ _ => rfl
  nil_sock_unarmed := fun _ => rfl
  open_nil_sock_empty_queue := fun h _ => absurd h hnotopen

private theorem ValidMachineAt.close_fields {mEntries phase active armed buf q}
    (hm : ValidMachineAt mEntries phase active armed buf q) :
    ValidMachineAt
      (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") mEntries)))
      (.atom "closed") active (.atom "false") buf .nil where
  h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
  h_phase := by simp [Term.mapLookup_mapPut]
  h_active := by simp [Term.mapLookup_mapPut, hm.h_active]
  h_armed := by simp [Term.mapLookup_mapPut]
  h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
  h_q := mapLookup_put_same "queue" _ _
  valid_phase := .inr (.inl rfl)
  valid_active := hm.valid_active
  valid_armed := .inr rfl
  valid_buf := hm.valid_buf
  valid_q := trivial
  closed_invariants := fun _ => ⟨rfl, rfl⟩
  draining_invariants := fun _ h => by simp at h
  armed_invariants := fun h => by simp at h

-- ---------------------------------------------------------------------------
-- 3. `ValidState` implies `syslog_invariant?`
-- ---------------------------------------------------------------------------

private theorem valid_active_eval {a : Term} (ha : ValidActive a) :
    Elixir.Cordial.SyslogServerUnboundedLawsTest.«valid_active?/1» a = .ok Term.true := by
  cases a with
  | atom s =>
    unfold ValidActive at ha
    by_cases h1 : s = "true"
    · subst h1; rfl
    · by_cases h2 : s = "false"
      · subst h2; rfl
      · by_cases h3 : s = "once"
        · subst h3; rfl
        · simp [h1, h2, h3] at ha
  | integer n =>
    unfold ValidActive at ha
    unfold Elixir.Cordial.SyslogServerUnboundedLawsTest.«valid_active?/1»
    have hgt : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.true := by
      simp [ha]
    simp [Erlang.erlang.«is_integer/1», hgt, Lynx.Except.andAlso, Term.true]
  | _ => cases ha

theorem valid_state_implies_invariant (state : Term) (hs : ValidState state) :
    Elixir.Cordial.SyslogServerUnboundedLawsTest.«syslog_server_unbounded_invariants:invariants:syslog/2»
      state .nil = .ok Term.true := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hm := hs.valid_mach
  unfold Elixir.Cordial.SyslogServerUnboundedLawsTest.«syslog_server_unbounded_invariants:invariants:syslog/2»
    Elixir.Cordial.SyslogServerUnboundedLawsTest.«syslog_invariant?/1»
  have hgm_mach := mapLookup_getMapKeys hs.h_mach
  have hgm_sock := mapLookup_getMapKeys hs.h_sock
  have hgm_act := mapLookup_getMapKeys hm.h_active
  have hgm_ph := mapLookup_getMapKeys hm.h_phase
  have hgm_arm := mapLookup_getMapKeys hm.h_armed
  have hgm_q := mapLookup_getMapKeys hm.h_q
  have hva := valid_active_eval hm.valid_active
  simp only [hgm_mach, hgm_sock, hgm_act, hgm_ph, hgm_arm, hgm_q, hva,
    pure, Except.pure, Except.bind, bind, Lynx.Except.andAlso, Lynx.Except.orElse, Term.true]
  rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · have hopen_ne : Erlang.erlang.«/=/2» (.atom "open") (.atom "closed") = .ok Term.true := rfl
    have hnot_dr : Elixir.Cordial.SyslogServerUnboundedLawsTest.«draining?/1» (.atom "open") =
        .ok Term.false := rfl
    rcases hm.valid_armed with rfl | rfl
    · have hq : q = .nil := (hm.armed_invariants rfl).2
      subst hq
      have hsock_ne : sock ≠ .atom "nil" := fun h => by
        have := hs.nil_sock_unarmed h; simp at this
      have hne : Erlang.erlang.«/=/2» sock (.atom "nil") = .ok Term.true := by
        unfold Erlang.erlang.«/=/2»; simp [hsock_ne, Term.true]
      simp [hopen_ne, hnot_dr, hne, Term.true, Term.false]
    · rcases neq_nil_bool sock with hne | hfe
      · simp [hopen_ne, hnot_dr, hne, Term.true, Term.false]
      · simp [hopen_ne, hnot_dr, hfe, Erlang.erlang.«not/1», Term.true, Term.false]
  · have hsock : sock = .atom "nil" := hs.closed_nil_sock rfl
    obtain ⟨harm, hq⟩ := hm.closed_invariants rfl
    subst hsock; subst harm; subst hq
    rfl
  · have hsock : sock = .atom "nil" := hs.draining_nil_sock err rfl
    obtain ⟨harm, hact, hd, tl, hq⟩ := hm.draining_invariants err rfl
    subst hsock; subst harm; subst hact; subst hq
    have hdr_ne : Erlang.erlang.«/=/2» (.tuple #[.atom "draining", err]) (.atom "closed") =
        .ok Term.true := by
      unfold Erlang.erlang.«/=/2»; simp [Term.true]
    have hdr_is : Elixir.Cordial.SyslogServerUnboundedLawsTest.«draining?/1»
        (.tuple #[.atom "draining", err]) = .ok Term.true := rfl
    have hq_ne : Erlang.erlang.«/=/2» (.cons hd tl) .nil = .ok Term.true := by
      unfold Erlang.erlang.«/=/2»; simp [Term.true]
    simp [hdr_ne, hdr_is, hq_ne, Erlang.erlang.«not/1», Erlang.erlang.«==/2», Term.true]
    rfl

-- ---------------------------------------------------------------------------
-- 4. Pure `Wire.NullFrame` / `Wire.Buffer` (:null) totality & preservation
-- ---------------------------------------------------------------------------

private theorem matchTail_aligned (bs : List UInt8) :
    Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Term.Bitstring.matchTail, Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchInteger_byte_bin (b : UInt8) (bs : List UInt8) :
    Term.Bitstring.matchInteger (bin (b :: bs)) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bin bs) :=
  Term.Bitstring.matchInteger_byte b bs (Term.Bitstring.valid_aligned _)

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Term.Bitstring.matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp only [Term.Bitstring.bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, Term.Bitstring.matchBinary, hbits, show n * 8 / 8 = n by omega]

private theorem list_drop_eq_cons {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    bs.drop k = bs[k]'hk :: bs.drop (k + 1) := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hk; omega)

private theorem find_null_spec (bs : List UInt8) (idx max : Nat) :
    (∃ k : Nat, ∃ hk : k < bs.length,
      bs[k]'hk = (0 : UInt8) ∧
      Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
        .ok (.tuple #[.atom "found", .integer (idx + k)])) ∨
    Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
      .ok (.atom "more") ∨
    Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
      .ok (.atom "too_large") := by
  induction bs generalizing idx with
  | nil =>
    right; left
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp [bin, Term.Bitstring.matchInteger_byte_nil, Term.Bitstring.matchEnd_byte_nil,
      Term.Bitstring.extract]
  | cons b rest ih =>
    cases hb : b.toNat with
    | zero =>
      left
      have hb0 : b = (0 : UInt8) := by
        apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact hb
      refine ⟨0, by simp, by simp [hb0], ?_⟩
      unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
      have hmi := matchInteger_byte_bin b rest
      have hmt := matchTail_aligned rest
      simp only [hmi, hb, Term.Bitstring.extract, hmt]
      rfl
    | succ m =>
      have hstep :
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (b :: rest)) (.integer idx) (.integer max) =
          Lynx.Except.guard (Erlang.erlang.«</2» (.integer idx) (.integer max))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» (.integer idx) (.integer 1)
              Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin rest) _3 (.integer max))
            (fun _ => pure (.atom "too_large")) := by
        have hmi := matchInteger_byte_bin b rest
        have hmt := matchTail_aligned rest
        conv => lhs; unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        simp only [hmi, hb, Term.Bitstring.extract, hmt]
      by_cases hlt : idx < max
      · have hlt_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Term.true := by
          simp [show (idx : Int) < (max : Int) by omega]
        have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
        have hrec :
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (b :: rest)) (.integer idx) (.integer max) =
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin rest) (.integer ((idx + 1 : Nat) : Int)) (.integer max) := by
          rw [hstep]
          simp only [hlt_eval, Erlang.erlang.«+/2», Lynx.Except.guard, Lynx.Except.tryWith,
            Term.true, bind, Except.bind, hidx]
        rcases ih (idx + 1) with ⟨k, hk, hzero, hfound⟩ | hmore | htoo
        · left
          have hsum : ((idx + 1 : Nat) : Int) + (k : Int) = (idx : Int) + ((k + 1 : Nat) : Int) := by omega
          exact ⟨k + 1, by simp; omega, by simp [hzero], by rw [hrec, hfound, hsum]⟩
        · right; left; rw [hrec, hmore]
        · right; right; rw [hrec, htoo]
      · have hge_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Term.false := by
          simp [show ¬ ((idx : Int) < (max : Int)) by omega]
        right; right
        rw [hstep]
        simp only [hge_eval, Lynx.Except.guard, Lynx.Except.tryWith, Term.false]
        rfl

private theorem null_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest])) ∨
    Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ err : Term,
      Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "error", err])) := by
  rcases find_null_spec bs 0 max with ⟨k, hk, hzero, hfound⟩ | hmore | htoo
  · left
    have hfound0 :
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
          .ok (.tuple #[.atom "found", .integer k]) := by
      simpa using hfound
    have hdrop : bs.drop k = (0 : UInt8) :: bs.drop (k + 1) := by
      rw [list_drop_eq_cons hk, hzero]
    have hmb := matchBinary_prefix bs k (by omega)
    rw [hdrop] at hmb
    have hmi0 := matchInteger_byte_bin (0 : UInt8) (bs.drop (k + 1))
    have hmt := matchTail_aligned (bs.drop (k + 1))
    refine ⟨bin (bs.take k), bs.drop (k + 1), by simp; omega, ?_⟩
    simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», hfound0, hmb, hmi0, hmt,
      Term.Bitstring.extract]
  · right; left
    have hmore0 :
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
          .ok (.atom "more") := hmore
    simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», hmore0]
  · right; right
    have htoo0 :
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
          .ok (.atom "too_large") := htoo
    refine ⟨Term.map
      [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
       (.atom "__exception__", .atom "true"),
       (.atom "reason", .atom "invalid_frame"),
       (.atom "detail", .atom "frame_too_large")], ?_⟩
    simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», Elixir.Cordial.Error.«new/2», htoo0]

private theorem drain_null_spec (max : Nat) :
    ∀ n : Nat, ∀ bs : List UInt8, bs.length = n →
      ∀ acc : List Term,
        (∃ (fs : List Term) (rest : List UInt8),
          Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") (bin bs) (.integer max) (Term.list acc) =
            .ok (.tuple #[.atom "ok", Term.list fs, bin rest])) ∨
        (∃ (fs : List Term) (err : Term),
          Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") (bin bs) (.integer max) (Term.list acc) =
            .ok (.tuple #[.atom "error", Term.list fs, err])) := by
  intro n
  refine Nat.strongRecOn n fun n ih bs hlen acc => ?_
  rcases null_take_spec bs max with ⟨frame, rest, hlt, hok⟩ | hmore | ⟨err, herr⟩
  · have hlt' : rest.length < n := by omega
    have htake : Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) := hok
    rcases ih rest.length hlt' rest rfl (frame :: acc) with ⟨fs, rem, hrem⟩ | ⟨fs, err, herr⟩
    · left
      refine ⟨fs, rem, ?_⟩
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [htake, bind, Except.bind]
      exact hrem
    · right
      refine ⟨fs, err, ?_⟩
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [htake, bind, Except.bind]
      exact herr
  · left
    have htake : Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "more", bin bs]) := hmore
    refine ⟨acc, bs, ?_⟩
    rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
    simp only [htake, bind, Except.bind, pure, Except.pure]
  · right
    have htake : Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null") (bin bs) (.integer max) =
        .ok (.tuple #[.atom "error", err]) := herr
    refine ⟨acc, err, ?_⟩
    rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
    simp only [htake, bind, Except.bind, pure, Except.pure]

private theorem reverse1_list (xs : List Term) :
    Erlang.lists.«reverse/1» (Term.list xs) = .ok (Term.list xs.reverse) := by
  cases xs with
  | nil => rfl
  | cons a xs1 =>
    cases xs1 with
    | nil => rfl
    | cons b xs2 =>
      cases xs2 with
      | nil => rfl
      | cons c xs3 =>
        change Erlang.lists.«reverse/2» (Term.list (c :: xs3)) (Term.list [b, a]) = _
        rw [Erlang.lists.«reverse/2_lists»]
        simp [List.reverse_cons, List.append_assoc]

private theorem validList_of_termList (xs : List Term) : ValidList (Term.list xs) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ih

private theorem buffer_feed_null_preserves {buf : Term} (hb : ValidBuffer buf)
    (cbs : List UInt8) :
    (∃ frames buf',
      Elixir.Cordial.Wire.Buffer.«feed/2» buf (bin cbs) =
        .ok (.tuple #[.atom "ok", frames, buf']) ∧
      ValidList frames ∧
      ValidBuffer buf') ∨
    (∃ frames err,
      Elixir.Cordial.Wire.Buffer.«feed/2» buf (bin cbs) =
        .ok (.tuple #[.atom "error", frames, err]) ∧
      ValidList frames) := by
  rcases hb with ⟨entries, ibs, max, rfl, hst, hfmt, hdata, hmax⟩
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "data", .atom "format", .atom "max_frame_size"]
        (.map entries) =
      [.atom "Elixir.Cordial.Wire.Buffer", bin ibs, .atom "null", .integer max] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hst, hdata, hfmt, hmax, Option.bind_some, Option.getD_some]
  have hcat :
      (Except.bind (Term.Bitstring.binarySegment (bin ibs) (.atom "all") 8)
        (fun s => Except.bind (Term.Bitstring.binarySegment (bin cbs) (.atom "all") 8)
          (fun t => Term.Bitstring.append s t))) = .ok (bin (ibs ++ cbs)) := by
    simp only [bin, Term.Bitstring.binarySegment_aligned, Except.bind, Term.Bitstring.append_bytes]
  have hmem : Term.isMember (.atom "null") [.atom "mux", .atom "length", .atom "null"] = Term.true := rfl
  rcases drain_null_spec max (ibs ++ cbs).length (ibs ++ cbs) rfl [] with ⟨fs, rest, hdrain⟩ | ⟨fs, err, herr⟩
  · left
    have hdrain' : Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") (bin (ibs ++ cbs)) (.integer max) .nil =
        .ok (.tuple #[.atom "ok", Term.list fs, bin rest]) := hdrain
    have hup := update_of_lookup (newV := bin rest) hdata
    refine ⟨Term.list fs.reverse, .map (Term.mapPut (.atom "data") (bin rest) entries), ?_,
      validList_of_termList _, ⟨_, rest, max, rfl,
        by simp [Term.mapLookup_mapPut, hst],
        by simp [Term.mapLookup_mapPut, hfmt],
        mapLookup_put_same "data" _ _,
        by simp [Term.mapLookup_mapPut, hmax]⟩⟩
    unfold Elixir.Cordial.Wire.Buffer.«feed/2»
    simp only [hkeys, hmem, is_binary_bin, Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith, Term.true]
    change (do
      let comb ← Except.bind (Term.Bitstring.binarySegment (bin ibs) (.atom "all") 8)
        (fun s => Except.bind (Term.Bitstring.binarySegment (bin cbs) (.atom "all") 8)
          (fun t => Term.Bitstring.append s t))
      let res ← Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") comb (.integer max) .nil
      match res with
      | Term.tuple ⟨[.atom "ok", rev, rest']⟩ => do
        let frames ← Erlang.lists.«reverse/1» rev
        let nextBuf ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
              (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              Lynx.Except.guard (Erlang.erlang.«is_map/1» (.map entries))
                (fun _ => Erlang.maps.«update/3» (.atom "data") rest' (.map entries))
                lynxMatchNext)
            (fun _ => .error (.error (.tuple #[.atom "badmap", .map entries])))
        pure (Term.tuple #[.atom "ok", frames, nextBuf])
      | Term.tuple ⟨[.atom "error", rev, err']⟩ => do
        let frames ← Erlang.lists.«reverse/1» rev
        pure (Term.tuple #[.atom "error", frames, err'])
      | other => .error (.error (.tuple #[.atom "case_clause", other]))) = _
    rw [hcat]
    simp only [hdrain', reverse1_list, hup, Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.true, pure, Except.pure, bind, Except.bind]
  · right
    have herr' : Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") (bin (ibs ++ cbs)) (.integer max) .nil =
        .ok (.tuple #[.atom "error", Term.list fs, err]) := herr
    refine ⟨Term.list fs.reverse, err, ?_, validList_of_termList _⟩
    unfold Elixir.Cordial.Wire.Buffer.«feed/2»
    simp only [hkeys, hmem, is_binary_bin, Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith, Term.true]
    change (do
      let comb ← Except.bind (Term.Bitstring.binarySegment (bin ibs) (.atom "all") 8)
        (fun s => Except.bind (Term.Bitstring.binarySegment (bin cbs) (.atom "all") 8)
          (fun t => Term.Bitstring.append s t))
      let res ← Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") comb (.integer max) .nil
      match res with
      | Term.tuple ⟨[.atom "ok", rev, rest']⟩ => do
        let frames ← Erlang.lists.«reverse/1» rev
        let nextBuf ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
              (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              Lynx.Except.guard (Erlang.erlang.«is_map/1» (.map entries))
                (fun _ => Erlang.maps.«update/3» (.atom "data") rest' (.map entries))
                lynxMatchNext)
            (fun _ => .error (.error (.tuple #[.atom "badmap", .map entries])))
        pure (Term.tuple #[.atom "ok", frames, nextBuf])
      | Term.tuple ⟨[.atom "error", rev, err']⟩ => do
        let frames ← Erlang.lists.«reverse/1» rev
        pure (Term.tuple #[.atom "error", frames, err'])
      | other => .error (.error (.tuple #[.atom "case_clause", other]))) = _
    rw [hcat]
    simp only [herr', reverse1_list, pure, Except.pure, bind, Except.bind]

-- ---------------------------------------------------------------------------
-- 5. Pure preservation lemmas for `Machine.Syslog`
-- ---------------------------------------------------------------------------

private theorem append_list_valid {xs ys : Term} (hxs : ValidList xs) (hys : ValidList ys) :
    ∃ zs, Elixir.Cordial.Machine.Syslog.«append_list/2» xs ys = .ok zs ∧ ValidList zs := by
  induction xs with
  | nil => exact ⟨ys, rfl, hys⟩
  | cons h t _ ih =>
    obtain ⟨zs, hzs, hv⟩ := ih hxs
    exact ⟨.cons h zs, by simp [Elixir.Cordial.Machine.Syslog.«append_list/2», hzs], hv⟩
  | _ => cases hxs

private theorem reverse2_openActions {xs acc : Term}
    (hxs : OpenActions xs) (hacc : OpenActions acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ OpenActions ys := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons hd tl _ ih =>
    obtain ⟨hhd, htl⟩ := hxs
    obtain ⟨ys, hys, hv⟩ := ih (acc := .cons hd acc) htl ⟨hhd, hacc⟩
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩
  | _ => cases hxs

private theorem reverse_openActions {xs : Term} (hxs : OpenActions xs) :
    ∃ ys, Erlang.lists.«reverse/1» xs = .ok ys ∧ OpenActions ys := by
  unfold Erlang.lists.«reverse/1»
  cases xs with
  | nil => exact ⟨.nil, rfl, trivial⟩
  | cons a r1 =>
    cases r1 with
    | nil => exact ⟨.cons a .nil, rfl, hxs⟩
    | cons b r2 =>
      cases r2 with
      | nil => exact ⟨.cons b (.cons a .nil), rfl, hxs.2.1, hxs.1, trivial⟩
      | cons c r3 =>
        exact reverse2_openActions (acc := .cons b (.cons a .nil)) hxs.2.2 ⟨hxs.2.1, hxs.1, trivial⟩
      | _ => cases hxs.2.2
    | _ => cases hxs.2
  | _ => cases hxs

private theorem deliveryAction_toOpen {a : Term} (ha : DeliveryAction a) : OpenAction a := by
  cases ha <;> trivial

private theorem deliveryActions_toOpen {xs : Term} (hxs : DeliveryActions xs) : OpenActions xs := by
  induction hxs with
  | nil => trivial
  | cons ha _ ih => exact ⟨deliveryAction_toOpen ha, ih⟩

private theorem reverse2_closingErrorActions {xs acc : Term}
    (hxs : DeliveryActions xs) (hacc : ClosingErrorActions acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ ClosingErrorActions ys := by
  induction hxs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons ha _ ih =>
    obtain ⟨ys, hys, hv⟩ := ih (.step ha hacc)
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩

private theorem reverse_closingErrorActions {rev err : Term} (hrev : DeliveryActions rev) :
    ∃ ys,
      Erlang.lists.«reverse/1»
        (.cons (.atom "close") (.cons (.tuple #[.atom "notify_error", err]) rev)) = .ok ys ∧
      ClosingErrorActions ys := by
  unfold Erlang.lists.«reverse/1»
  cases hrev with
  | nil =>
    exact ⟨.cons (.tuple #[.atom "notify_error", err]) (.cons (.atom "close") .nil), rfl, .terminal err⟩
  | cons ha hr =>
    exact reverse2_closingErrorActions (.cons ha hr) (.terminal err)

private theorem reverse2_deliveryActions {xs acc : Term}
    (hxs : DeliveryActions xs) (hacc : DeliveryActions acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ DeliveryActions ys := by
  induction hxs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons ha _ ih =>
    obtain ⟨ys, hys, hv⟩ := ih (.cons ha hacc)
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩

private theorem reverse_deliveryActions {xs : Term} (hxs : DeliveryActions xs) :
    ∃ ys, Erlang.lists.«reverse/1» xs = .ok ys ∧ DeliveryActions ys := by
  unfold Erlang.lists.«reverse/1»
  cases hxs with
  | nil => exact ⟨.nil, rfl, .nil⟩
  | cons ha1 hr1 =>
    cases hr1 with
    | nil => exact ⟨.cons _ .nil, rfl, .cons ha1 .nil⟩
    | cons ha2 hr2 =>
      cases hr2 with
      | nil => exact ⟨.cons _ (.cons _ .nil), rfl, .cons ha2 (.cons ha1 .nil)⟩
      | cons ha3 hr3 =>
        exact reverse2_deliveryActions (.cons ha3 hr3) (.cons ha2 (.cons ha1 .nil))

private theorem reverse2_drainingCloseActions {xs acc : Term}
    (hxs : DeliveryActions xs) (hacc : DrainingCloseActions acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ DrainingCloseActions ys := by
  induction hxs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons ha _ ih =>
    obtain ⟨ys, hys, hv⟩ := ih (.step ha hacc)
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩

private theorem reverse_drainingCloseActions {rev : Term} (hrev : DeliveryActions rev) :
    ∃ ys,
      Erlang.lists.«reverse/1» (.cons (.atom "close") rev) = .ok ys ∧
      DrainingCloseActions ys := by
  unfold Erlang.lists.«reverse/1»
  cases hrev with
  | nil => exact ⟨.cons (.atom "close") .nil, rfl, .close⟩
  | cons ha1 hr1 =>
    cases hr1 with
    | nil => exact ⟨.cons _ (.cons (.atom "close") .nil), rfl, .step ha1 .close⟩
    | cons ha2 hr2 =>
      exact reverse2_drainingCloseActions (.cons ha2 hr2) (.step ha1 .close)

private theorem reverse2_drainingErrorActions {xs acc : Term}
    (hxs : DeliveryActions xs) (hacc : DrainingErrorActions acc) :
    ∃ ys, Erlang.lists.«reverse/2» xs acc = .ok ys ∧ DrainingErrorActions ys := by
  induction hxs generalizing acc with
  | nil => exact ⟨acc, rfl, hacc⟩
  | cons ha _ ih =>
    obtain ⟨ys, hys, hv⟩ := ih (.step ha hacc)
    exact ⟨ys, by rw [Erlang.lists.«reverse/2»]; exact hys, hv⟩

private theorem reverse_drainingErrorActions {rev err : Term} (hrev : DeliveryActions rev) :
    ∃ ys,
      Erlang.lists.«reverse/1» (.cons (.tuple #[.atom "notify_error", err]) rev) = .ok ys ∧
      DrainingErrorActions ys := by
  unfold Erlang.lists.«reverse/1»
  cases hrev with
  | nil => exact ⟨.cons (.tuple #[.atom "notify_error", err]) .nil, rfl, .terminal err⟩
  | cons ha1 hr1 =>
    cases hr1 with
    | nil => exact ⟨.cons _ (.cons (.tuple #[.atom "notify_error", err]) .nil), rfl, .step ha1 (.terminal err)⟩
    | cons ha2 hr2 =>
      exact reverse2_drainingErrorActions (.cons ha2 hr2) (.step ha1 (.terminal err))

private theorem drain_entries_preserves {q active rev : Term}
    (hq : ValidList q) (ha : ValidActive active) (hrev : DeliveryActions rev) :
    ∃ active' q' acts',
      Elixir.Cordial.Machine.Syslog.«drain_entries/3» q active rev =
        .ok (.tuple #[active', q', acts']) ∧
      ValidActive active' ∧
      ValidList q' ∧
      DeliveryActions acts' ∧
      (q = .nil → q' = .nil) ∧
      (∀ hd tl, q' = .cons hd tl → active' = .atom "false") := by
  induction q generalizing active rev with
  | nil =>
    exact ⟨active, .nil, rev, by unfold Elixir.Cordial.Machine.Syslog.«drain_entries/3»; rfl,
      ha, trivial, hrev, fun _ => rfl, fun _ _ h => by cases h⟩
  | cons hd tl _ ih =>
    cases active with
    | atom s =>
      unfold ValidActive at ha
      by_cases h1 : s = "true"
      · subst h1
        obtain ⟨a', q', acts', hrec, hva', hvq', hvacts', _, hrem_f⟩ :=
          ih (active := .atom "true") (rev := .cons (.tuple #[.atom "deliver", hd]) rev)
            hq trivial (.cons (.deliver hd) hrev)
        refine ⟨a', q', acts', ?_, hva', hvq', hvacts', (fun h => by cases h), hrem_f⟩
        unfold Elixir.Cordial.Machine.Syslog.«drain_entries/3»
        exact hrec
      · by_cases h2 : s = "once"
        · subst h2
          exact ⟨.atom "false", tl, .cons (.tuple #[.atom "deliver", hd]) rev, rfl,
            trivial, hq, .cons (.deliver hd) hrev, (fun h => by cases h), fun _ _ _ => rfl⟩
        · by_cases h3 : s = "false"
          · subst h3
            refine ⟨.atom "false", .cons hd tl, rev, ?_, trivial, hq, hrev,
              (fun h => by cases h), fun _ _ _ => rfl⟩
            unfold Elixir.Cordial.Machine.Syslog.«drain_entries/3»
            simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
          · simp [h1, h2, h3] at ha
    | integer n =>
      unfold ValidActive at ha
      by_cases h1 : n = 1
      · subst h1
        exact ⟨.atom "false", tl, .cons (.atom "notify_passive") (.cons (.tuple #[.atom "deliver", hd]) rev),
          rfl, trivial, hq, .cons .passive (.cons (.deliver hd) hrev),
          (fun h => by cases h), fun _ _ _ => rfl⟩
      · have hgt1 : n > 1 := by omega
        have hpos : n - 1 > 0 := by omega
        obtain ⟨a', q', acts', hrec, hva', hvq', hvacts', _, hrem_f⟩ :=
          ih (active := .integer (n - 1)) (rev := .cons (.tuple #[.atom "deliver", hd]) rev)
            hq hpos (.cons (.deliver hd) hrev)
        refine ⟨a', q', acts', ?_, hva', hvq', hvacts', (fun h => by cases h), hrem_f⟩
        have hgt_eval : Erlang.erlang.«>/2» (.integer n) (.integer 1) = .ok Term.true := by
          simp [hgt1]
        have hsub : Erlang.erlang.«-/2» (.integer n) (.integer 1) = .ok (.integer (n - 1)) := rfl
        conv => lhs; unfold Elixir.Cordial.Machine.Syslog.«drain_entries/3»
        cases n with
        | ofNat m =>
          cases m with
          | zero => exact absurd hgt1 (by decide)
          | succ k =>
            cases k with
            | zero => exact absurd rfl h1
            | succ j =>
              simp only [Erlang.erlang.«is_integer/1», hgt_eval, hsub, Lynx.Except.andAlso,
                Lynx.Except.guard, Lynx.Except.tryWith, Term.true, bind, Except.bind]
              exact hrec
        | negSucc _ => exact absurd hgt1 (by omega)
    | _ => cases ha
  | _ => cases hq

private theorem has_credit_bool {a : Term} (ha : ValidActive a) :
    Elixir.Cordial.Machine.Syslog.«has_credit?/1» a = .ok Term.true ∨
    Elixir.Cordial.Machine.Syslog.«has_credit?/1» a = .ok Term.false := by
  cases a with
  | atom s =>
    unfold ValidActive at ha
    by_cases h1 : s = "true"
    · subst h1; left; rfl
    · by_cases h2 : s = "once"
      · subst h2; left; rfl
      · by_cases h3 : s = "false"
        · subst h3; right
          unfold Elixir.Cordial.Machine.Syslog.«has_credit?/1»
          simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
        · simp [h1, h2, h3] at ha
  | integer n =>
    unfold ValidActive at ha
    left
    unfold Elixir.Cordial.Machine.Syslog.«has_credit?/1»
    have hgt : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.true := by simp [ha]
    simp [Erlang.erlang.«is_integer/1», hgt, Lynx.Except.andAlso, Term.true]
  | _ => cases ha

private theorem flush_preserves {entries active armed buf q rev}
    (hm : ValidMachineAt entries (.atom "open") active armed buf q)
    (hrev : DeliveryActions rev) :
    ∃ entries' active' armed' q' acts,
      Elixir.Cordial.Machine.Syslog.«flush/2» (.map entries) rev =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "open") active' armed' buf q' ∧
      OpenActions acts := by
  obtain ⟨a', q', dacts, hdrain, hva', hvq', hvd, hqnil, _⟩ :=
    drain_entries_preserves hm.valid_q hm.valid_active hrev
  have hvdOpen : OpenActions dacts := deliveryActions_toOpen hvd
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "active", .atom "queue", .atom "socket_armed?"]
        (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", active, q, armed] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_active, hm.h_q, hm.h_armed, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Syslog.«flush/2»
  simp only [hkeys, hdrain, bind, Except.bind]
  have hup_a := update_of_lookup (newV := a') hm.h_active
  have hup_q : Erlang.maps.«update/3» (.atom "queue") q' (.map (Term.mapPut (.atom "active") a' entries)) =
      .ok (.map (Term.mapPut (.atom "queue") q' (Term.mapPut (.atom "active") a' entries))) :=
    update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  have hup_q_nil : Erlang.maps.«update/3» (.atom "queue") .nil (.map (Term.mapPut (.atom "active") a' entries)) =
      .ok (.map (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries))) :=
    update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  have hup_arm :
      Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "true")
        (.map (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries))) =
      .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "true")
        (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries)))) :=
    update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
  cases hq'_eq : q' with
  | nil =>
    rcases hm.valid_armed with rfl | rfl
    · obtain ⟨acts, hrev_eq, hvacts⟩ := reverse_openActions hvdOpen
      refine ⟨Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries),
        a', .atom "true", .nil, acts, ?_, {
        h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
        h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
        h_active := by simp [Term.mapLookup_mapPut]
        h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
        h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
        h_q := mapLookup_put_same "queue" _ _
        valid_phase := .inl rfl
        valid_active := hva'
        valid_armed := .inl rfl
        valid_buf := hm.valid_buf
        valid_q := trivial
        closed_invariants := fun h => by simp at h
        draining_invariants := fun _ h => by simp at h
        armed_invariants := fun _ => ⟨rfl, rfl⟩
      }, hvacts⟩
      simp only [Erlang.erlang.«==/2», Erlang.erlang.«not/1», Lynx.Except.andAlso,
        Lynx.Except.guard, Lynx.Except.tryWith, Term.isMember, Term.true, Term.false,
        Erlang.erlang.«is_map/1», hup_a, hup_q_nil, hrev_eq, pure, Except.pure, bind, Except.bind]
      rfl
    · rcases has_credit_bool hva' with hcred | hnocred
      · obtain ⟨acts, hrev_eq, hvacts⟩ :=
          reverse_openActions (xs := .cons (.atom "pull_socket") dacts) ⟨trivial, hvdOpen⟩
        refine ⟨Term.mapPut (.atom "socket_armed?") (.atom "true")
            (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries)),
          a', .atom "true", .nil, acts, ?_, {
          h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
          h_active := by simp [Term.mapLookup_mapPut]
          h_armed := mapLookup_put_same "socket_armed?" _ _
          h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
          h_q := by simp [Term.mapLookup_mapPut]
          valid_phase := .inl rfl
          valid_active := hva'
          valid_armed := .inl rfl
          valid_buf := hm.valid_buf
          valid_q := trivial
          closed_invariants := fun h => by simp at h
          draining_invariants := fun _ h => by simp at h
          armed_invariants := fun _ => ⟨rfl, rfl⟩
        }, hvacts⟩
        simp only [Erlang.erlang.«==/2», Erlang.erlang.«not/1», hcred, Lynx.Except.andAlso,
          Lynx.Except.guard, Lynx.Except.tryWith, Term.isMember, Term.true, Term.false,
          Erlang.erlang.«is_map/1», hup_a, hup_q_nil, hup_arm, hrev_eq,
          pure, Except.pure, bind, Except.bind]
        rfl
      · obtain ⟨acts, hrev_eq, hvacts⟩ := reverse_openActions hvdOpen
        refine ⟨Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") a' entries),
          a', .atom "false", .nil, acts, ?_, {
          h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
          h_active := by simp [Term.mapLookup_mapPut]
          h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
          h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
          h_q := mapLookup_put_same "queue" _ _
          valid_phase := .inl rfl
          valid_active := hva'
          valid_armed := .inr rfl
          valid_buf := hm.valid_buf
          valid_q := trivial
          closed_invariants := fun h => by simp at h
          draining_invariants := fun _ h => by simp at h
          armed_invariants := fun h => by simp at h
        }, hvacts⟩
        simp only [Erlang.erlang.«==/2», Erlang.erlang.«not/1», hnocred, Lynx.Except.andAlso,
          Lynx.Except.guard, Lynx.Except.tryWith, Term.isMember, Term.true, Term.false,
          Erlang.erlang.«is_map/1», hup_a, hup_q_nil, hrev_eq, pure, Except.pure, bind, Except.bind]
        rfl
  | cons hd' tl' =>
    have harm_false : armed = .atom "false" := by
      rcases hm.valid_armed with rfl | rfl
      · have hq0 := (hm.armed_invariants rfl).2
        have := hqnil hq0; rw [hq'_eq] at this; cases this
      · rfl
    subst harm_false
    obtain ⟨acts, hrev_eq, hvacts⟩ := reverse_openActions hvdOpen
    refine ⟨Term.mapPut (.atom "queue") (.cons hd' tl') (Term.mapPut (.atom "active") a' entries),
      a', .atom "false", .cons hd' tl', acts, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
      h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
      h_active := by simp [Term.mapLookup_mapPut]
      h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
      h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
      h_q := mapLookup_put_same "queue" _ _
      valid_phase := .inl rfl
      valid_active := hva'
      valid_armed := .inr rfl
      valid_buf := hm.valid_buf
      valid_q := by rw [← hq'_eq]; exact hvq'
      closed_invariants := fun h => by simp at h
      draining_invariants := fun _ h => by simp at h
      armed_invariants := fun h => by simp at h
    }, hvacts⟩
    have hneq_nil : Erlang.erlang.«==/2» (.cons hd' tl') .nil = .ok Term.false := rfl
    have hmf : Term.isMember (.atom "false") [.atom "false", .atom "nil"] = Term.true := rfl
    simp only [hneq_nil, hmf, Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith,
      Term.true, Term.false, Erlang.erlang.«is_map/1», hup_a, hrev_eq,
      pure, Except.pure, bind, Except.bind]
    rw [hq'_eq] at hup_q
    simp only [hup_q]
  | _ => rw [hq'_eq] at hvq'; cases hvq'

private theorem init_machine_preserves {entries active buf}
    (hm : ValidMachineAt entries (.atom "open") active (.atom "false") buf .nil) :
    ∃ entries' active' armed' acts,
      Elixir.Cordial.Machine.Syslog.«init/1» (.map entries) = .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "open") active' armed' buf .nil ∧
      (acts = .nil ∧ armed' = .atom "false" ∨ acts = .cons (.atom "pull_socket") .nil ∧ armed' = .atom "true") := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", .atom "open"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkeys4 : Term.getMapKeys [.atom "__struct__", .atom "active", .atom "queue", .atom "socket_armed?"]
      (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", active, .nil, .atom "false"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_active, hm.h_q, hm.h_armed, Option.bind_some, Option.getD_some]
  have hup_a := update_of_lookup (newV := active) hm.h_active
  have hup_q : Erlang.maps.«update/3» (.atom "queue") .nil (.map (Term.mapPut (.atom "active") active entries)) =
      .ok (.map (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") active entries))) :=
    update_of_lookup (v := .nil) (by simp [Term.mapLookup_mapPut, hm.h_q])
  have hup_arm :
      Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "true")
        (.map (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") active entries))) =
      .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "true")
        (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") active entries)))) :=
    update_of_lookup (v := .atom "false") (by simp [Term.mapLookup_mapPut, hm.h_armed])
  unfold Elixir.Cordial.Machine.Syslog.«init/1» Elixir.Cordial.Machine.Syslog.«flush/2»
  simp only [hkeys, hkeys4]
  have hdrain : Elixir.Cordial.Machine.Syslog.«drain_entries/3» .nil active .nil =
      .ok (.tuple #[active, .nil, .nil]) := by
    unfold Elixir.Cordial.Machine.Syslog.«drain_entries/3»; rfl
  simp only [hdrain, bind, Except.bind]
  rcases has_credit_bool hm.valid_active with hcred | hnocred
  · refine ⟨Term.mapPut (.atom "socket_armed?") (.atom "true")
        (Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") active entries)),
      active, .atom "true", .cons (.atom "pull_socket") .nil, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
      h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
      h_active := by simp [Term.mapLookup_mapPut]
      h_armed := mapLookup_put_same "socket_armed?" _ _
      h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
      h_q := by simp [Term.mapLookup_mapPut]
      valid_phase := .inl rfl
      valid_active := hm.valid_active
      valid_armed := .inl rfl
      valid_buf := hm.valid_buf
      valid_q := trivial
      closed_invariants := fun h => by simp at h
      draining_invariants := fun _ h => by simp at h
      armed_invariants := fun _ => ⟨rfl, rfl⟩
    }, .inr ⟨rfl, rfl⟩⟩
    simp only [Erlang.erlang.«==/2», Erlang.erlang.«not/1», hcred, Lynx.Except.andAlso,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.isMember, Term.true, Term.false,
      Erlang.erlang.«is_map/1», hup_a, hup_q, hup_arm, Erlang.lists.«reverse/1»,
      pure, Except.pure, bind, Except.bind]
    rfl
  · refine ⟨Term.mapPut (.atom "queue") .nil (Term.mapPut (.atom "active") active entries),
      active, .atom "false", .nil, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
      h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
      h_active := by simp [Term.mapLookup_mapPut]
      h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
      h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
      h_q := mapLookup_put_same "queue" _ _
      valid_phase := .inl rfl
      valid_active := hm.valid_active
      valid_armed := .inr rfl
      valid_buf := hm.valid_buf
      valid_q := trivial
      closed_invariants := fun h => by simp at h
      draining_invariants := fun _ h => by simp at h
      armed_invariants := fun h => by simp at h
    }, .inl ⟨rfl, rfl⟩⟩
    simp only [Erlang.erlang.«==/2», Erlang.erlang.«not/1», hnocred, Lynx.Except.andAlso,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.isMember, Term.true, Term.false,
      Erlang.erlang.«is_map/1», hup_a, hup_q, Erlang.lists.«reverse/1»,
      pure, Except.pure, bind, Except.bind]
    rfl

private theorem merge_active_pos {current : Term} {n : Int}
    (hc : ValidActive current) (hn : n > 0) :
    ∃ k : Int, k > 0 ∧
      Elixir.Cordial.Machine.Syslog.«merge_active/2» current (.integer n) = .ok (.integer k) := by
  unfold Elixir.Cordial.Machine.Syslog.«merge_active/2»
  have hgn : Erlang.erlang.«>/2» (.integer n) (.integer 0) = .ok Term.true := by simp [hn]
  cases current with
  | integer m =>
    unfold ValidActive at hc
    have hgm : Erlang.erlang.«>/2» (.integer m) (.integer 0) = .ok Term.true := by simp [hc]
    refine ⟨m + n, by omega, ?_⟩
    simp [Erlang.erlang.«is_integer/1», hgm, hgn, Lynx.Except.andAlso, Term.true]
  | atom s =>
    refine ⟨n, hn, ?_⟩
    simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
  | _ => cases hc

private theorem merge_active_atom {current : Term} (hc : ValidActive current) (s : String) :
    Elixir.Cordial.Machine.Syslog.«merge_active/2» current (.atom s) = .ok (.atom s) := by
  unfold Elixir.Cordial.Machine.Syslog.«merge_active/2»
  cases current with
  | integer m =>
    unfold ValidActive at hc
    have hgm : Erlang.erlang.«>/2» (.integer m) (.integer 0) = .ok Term.true := by simp [hc]
    simp [Erlang.erlang.«is_integer/1», hgm, Lynx.Except.andAlso, Term.true, Term.false]
  | atom _ =>
    simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
  | _ => cases hc

private theorem flush_draining_preserves {entries err active buf q rev}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Machine.Syslog"))
    (h_phase : Term.mapLookup entries (.atom "phase") = some (.tuple #[.atom "draining", err]))
    (h_active : Term.mapLookup entries (.atom "active") = some active)
    (h_armed : Term.mapLookup entries (.atom "socket_armed?") = some (.atom "false"))
    (h_buf : Term.mapLookup entries (.atom "buffer") = some buf)
    (h_q : Term.mapLookup entries (.atom "queue") = some q)
    (valid_active : ValidActive active)
    (valid_buf : ValidBuffer buf)
    (valid_q : ValidList q)
    (hrev : DeliveryActions rev) :
    (∃ entries' active' acts,
      Elixir.Cordial.Machine.Syslog.«flush_draining/3» (.map entries) err rev =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") active' (.atom "false") buf .nil ∧
      DrainingErrorActions acts) ∨
    (∃ entries' active' q' acts,
      Elixir.Cordial.Machine.Syslog.«flush_draining/3» (.map entries) err rev =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.tuple #[.atom "draining", err]) active' (.atom "false") buf q' ∧
      DeliveryActions acts) := by
  obtain ⟨a', q', dacts, hdrain, hva', hvq', hvd, _, hrem_f⟩ :=
    drain_entries_preserves valid_q valid_active hrev
  have hkeys :
      Term.getMapKeys [.atom "__struct__", .atom "active", .atom "queue"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", active, q] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, h_struct, h_active, h_q, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Syslog.«flush_draining/3»
  simp only [hkeys, hdrain, bind, Except.bind]
  cases hq'_eq : q' with
  | nil =>
    left
    obtain ⟨acts, hrev_eq, hvacts⟩ := reverse_drainingErrorActions (err := err) hvd
    have hup_p := update_of_lookup (newV := .atom "closed") h_phase
    have hup_a : Erlang.maps.«update/3» (.atom "active") a'
        (.map (Term.mapPut (.atom "phase") (.atom "closed") entries)) =
        .ok (.map (Term.mapPut (.atom "active") a'
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) :=
      update_of_lookup (v := active) (by simp [Term.mapLookup_mapPut, h_active])
    have hup_q : Erlang.maps.«update/3» (.atom "queue") .nil
        (.map (Term.mapPut (.atom "active") a'
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) =
        .ok (.map (Term.mapPut (.atom "queue") .nil
          (Term.mapPut (.atom "active") a'
            (Term.mapPut (.atom "phase") (.atom "closed") entries)))) :=
      update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, h_q])
    refine ⟨Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "active") a'
          (Term.mapPut (.atom "phase") (.atom "closed") entries)),
      a', acts, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, h_struct]
      h_phase := by simp [Term.mapLookup_mapPut]
      h_active := by simp [Term.mapLookup_mapPut]
      h_armed := by simp [Term.mapLookup_mapPut, h_armed]
      h_buf := by simp [Term.mapLookup_mapPut, h_buf]
      h_q := mapLookup_put_same "queue" _ _
      valid_phase := .inr (.inl rfl)
      valid_active := hva'
      valid_armed := .inr rfl
      valid_buf := valid_buf
      valid_q := trivial
      closed_invariants := fun _ => ⟨rfl, rfl⟩
      draining_invariants := fun _ h => by simp at h
      armed_invariants := fun h => by simp at h
    }, hvacts⟩
    simp only [hrev_eq, hup_p, hup_a, hup_q, Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.true, pure, Except.pure]
  | cons hd' tl' =>
    right
    have ha'_false : a' = .atom "false" := hrem_f hd' tl' hq'_eq
    obtain ⟨acts, hrev_eq, hvacts⟩ := reverse_deliveryActions hvd
    have hup_a := update_of_lookup (newV := a') h_active
    have hup_q : Erlang.maps.«update/3» (.atom "queue") (.cons hd' tl')
        (.map (Term.mapPut (.atom "active") a' entries)) =
        .ok (.map (Term.mapPut (.atom "queue") (.cons hd' tl')
          (Term.mapPut (.atom "active") a' entries))) :=
      update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, h_q])
    refine ⟨Term.mapPut (.atom "queue") (.cons hd' tl') (Term.mapPut (.atom "active") a' entries),
      a', .cons hd' tl', acts, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, h_struct]
      h_phase := by simp [Term.mapLookup_mapPut, h_phase]
      h_active := by simp [Term.mapLookup_mapPut]
      h_armed := by simp [Term.mapLookup_mapPut, h_armed]
      h_buf := by simp [Term.mapLookup_mapPut, h_buf]
      h_q := mapLookup_put_same "queue" _ _
      valid_phase := .inr (.inr ⟨err, rfl⟩)
      valid_active := hva'
      valid_armed := .inr rfl
      valid_buf := valid_buf
      valid_q := by rw [← hq'_eq]; exact hvq'
      closed_invariants := fun h => by simp at h
      draining_invariants := fun _ _ => ⟨rfl, ha'_false, hd', tl', rfl⟩
      armed_invariants := fun h => by simp at h
    }, hvacts⟩
    simp only [hrev_eq, hup_a, hup_q, Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.true, pure, Except.pure]
  | _ => rw [hq'_eq] at hvq'; cases hvq'

private theorem set_active_preserves {entries active armed buf q mode}
    (hm : ValidMachineAt entries (.atom "open") active armed buf q) :
    (∃ entries' active' armed' q' acts,
      Elixir.Cordial.Machine.Syslog.«set_active/2» (.map entries) mode =
        .ok (.tuple #[.atom "ok", .map entries', acts]) ∧
      ValidMachineAt entries' (.atom "open") active' armed' buf q' ∧
      OpenActions acts) ∨
    (∃ err,
      Elixir.Cordial.Machine.Syslog.«set_active/2» (.map entries) mode =
        .ok (.tuple #[.atom "error", err])) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", .atom "open"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkeys3 : Term.getMapKeys [.atom "__struct__", .atom "active", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", active, .atom "open"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_active, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkey1 : Term.getMapKeys [.atom "__struct__"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog"] := mapLookup_getMapKeys hm.h_struct
  unfold Elixir.Cordial.Machine.Syslog.«set_active/2»
  simp only [hkeys, hkeys3]
  split
  · rename_i heq; simp at heq
  cases hmode : mode with
  | integer n =>
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        left
        have hup := update_of_lookup (newV := .atom "false") hm.h_active
        have hm_f : ValidMachineAt (Term.mapPut (.atom "active") (.atom "false") entries)
            (.atom "open") (.atom "false") armed buf q := {
          h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
          h_active := mapLookup_put_same "active" _ _
          h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
          h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
          h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
          valid_phase := .inl rfl
          valid_active := trivial
          valid_armed := hm.valid_armed
          valid_buf := hm.valid_buf
          valid_q := hm.valid_q
          closed_invariants := fun h => by simp at h
          draining_invariants := fun _ h => by simp at h
          armed_invariants := hm.armed_invariants
        }
        obtain ⟨e', a', arm', q', acts, hfl, hvm', hvacts⟩ :=
          flush_preserves hm_f (rev := Term.list [.atom "notify_passive"]) (.cons .passive .nil)
        refine ⟨e', a', arm', q', acts, ?_, hvm', hvacts⟩
        split
        · simp only [hkeys, Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
            hup, hfl, pure, Except.pure, bind, Except.bind]
        · exfalso; simp_all
      | succ k =>
        left
        have hpos : (Int.ofNat (k + 1)) > 0 := by change ((k + 1 : Nat) : Int) > 0; omega
        obtain ⟨k', hk'pos, hmerge⟩ := merge_active_pos hm.valid_active hpos
        have hup := update_of_lookup (newV := .integer k') hm.h_active
        have hm_n : ValidMachineAt (Term.mapPut (.atom "active") (.integer k') entries)
            (.atom "open") (.integer k') armed buf q := {
          h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
          h_active := mapLookup_put_same "active" _ _
          h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
          h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
          h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
          valid_phase := .inl rfl
          valid_active := hk'pos
          valid_armed := hm.valid_armed
          valid_buf := hm.valid_buf
          valid_q := hm.valid_q
          closed_invariants := fun h => by simp at h
          draining_invariants := fun _ h => by simp at h
          armed_invariants := hm.armed_invariants
        }
        obtain ⟨e', a', arm', q', acts, hfl, hvm', hvacts⟩ := flush_preserves hm_n (rev := .nil) .nil
        have hgt : Erlang.erlang.«>/2» (.integer (Int.ofNat (k + 1))) (.integer 0) = .ok Term.true := by
          simp
        have hnotmem : Term.isMember (.integer (Int.ofNat (k + 1))) [.atom "true", .atom "false", .atom "once"] =
            Term.false := rfl
        refine ⟨e', a', arm', q', acts, ?_, hvm', hvacts⟩
        simp only [hnotmem, Erlang.erlang.«is_integer/1», hgt, hmerge, Lynx.Except.orElse,
          Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.true, Term.false,
          Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
    | negSucc k =>
      right
      have hngt : Erlang.erlang.«>/2» (.integer (Int.negSucc k)) (.integer 0) = .ok Term.false := by
        simp [show ¬ (Int.negSucc k > 0) by omega]
      have hnotmem : Term.isMember (.integer (Int.negSucc k)) [.atom "true", .atom "false", .atom "once"] =
          Term.false := rfl
      refine ⟨Term.map
        [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
         (.atom "__exception__", .atom "true"),
         (.atom "reason", .atom "invalid_option"),
         (.atom "detail", .tuple #[.atom "active", .integer (Int.negSucc k)])], ?_⟩
      simp only [hkey1, hnotmem, Erlang.erlang.«is_integer/1», hngt, Lynx.Except.orElse,
        Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.true, Term.false,
        Elixir.Cordial.Error.«new/2», pure, Except.pure, bind, Except.bind]
      split
      · rename_i h; simp at h
      · rfl
  | atom s =>
    by_cases hmem : s = "true" ∨ s = "false" ∨ s = "once"
    · left
      have hva : ValidActive (.atom s) := by rcases hmem with rfl | rfl | rfl <;> trivial
      have hm_mem : Term.isMember (.atom s) [.atom "true", .atom "false", .atom "once"] = Term.true := by
        rcases hmem with rfl | rfl | rfl <;> rfl
      have hmerge := merge_active_atom hm.valid_active s
      have hup := update_of_lookup (newV := .atom s) hm.h_active
      have hm_s : ValidMachineAt (Term.mapPut (.atom "active") (.atom s) entries)
          (.atom "open") (.atom s) armed buf q := {
        h_struct := by simp [Term.mapLookup_mapPut, hm.h_struct]
        h_phase := by simp [Term.mapLookup_mapPut, hm.h_phase]
        h_active := mapLookup_put_same "active" _ _
        h_armed := by simp [Term.mapLookup_mapPut, hm.h_armed]
        h_buf := by simp [Term.mapLookup_mapPut, hm.h_buf]
        h_q := by simp [Term.mapLookup_mapPut, hm.h_q]
        valid_phase := .inl rfl
        valid_active := hva
        valid_armed := hm.valid_armed
        valid_buf := hm.valid_buf
        valid_q := hm.valid_q
        closed_invariants := fun h => by simp at h
        draining_invariants := fun _ h => by simp at h
        armed_invariants := hm.armed_invariants
      }
      obtain ⟨e', a', arm', q', acts, hfl, hvm', hvacts⟩ := flush_preserves hm_s (rev := .nil) .nil
      refine ⟨e', a', arm', q', acts, ?_, hvm', hvacts⟩
      simp only [hm_mem, hmerge, Lynx.Except.orElse, Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
        Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
    · right
      have h1 : s ≠ "true" := fun h => hmem (.inl h)
      have h2 : s ≠ "false" := fun h => hmem (.inr (.inl h))
      have h3 : s ≠ "once" := fun h => hmem (.inr (.inr h))
      have hnotmem : Term.isMember (.atom s) [.atom "true", .atom "false", .atom "once"] = Term.false := by
        simp [Term.isMember, Term.false, h1, h2, h3]
      refine ⟨Term.map
        [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
         (.atom "__exception__", .atom "true"),
         (.atom "reason", .atom "invalid_option"),
         (.atom "detail", .tuple #[.atom "active", .atom s])], ?_⟩
      simp only [hkey1, hnotmem, Erlang.erlang.«is_integer/1», Lynx.Except.orElse,
        Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.false,
        Elixir.Cordial.Error.«new/2», pure, Except.pure, bind, Except.bind]
      split
      · rename_i h; simp at h
      · rfl
  | _ =>
    right
    refine ⟨Term.map
      [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
       (.atom "__exception__", .atom "true"),
       (.atom "reason", .atom "invalid_option"),
       (.atom "detail", .tuple #[.atom "active", mode])], ?_⟩
    rw [hmode]
    have hnotmem : ∀ x, x = mode → Term.isMember x [.atom "true", .atom "false", .atom "once"] = Term.false := by
      intro x hx; subst hx; rw [hmode]; rfl
    have hnotint : ∀ x, x = mode → Erlang.erlang.«is_integer/1» x = .ok Term.false := by
      intro x hx; subst hx; rw [hmode]; rfl
    simp only [hkey1, hnotmem _ rfl, hnotint _ rfl, ← hmode, Lynx.Except.orElse, Lynx.Except.andAlso,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.false, Elixir.Cordial.Error.«new/2»,
      pure, Except.pure, bind, Except.bind]
    split
    · rename_i h; simp at h
    · rfl

private theorem set_active_draining_preserves {entries err active buf q mode}
    (hm : ValidMachineAt entries (.tuple #[.atom "draining", err]) active (.atom "false") buf q) :
    (∃ entries' active' acts,
      Elixir.Cordial.Machine.Syslog.«set_active/2» (.map entries) mode =
        .ok (.tuple #[.atom "ok", .map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") active' (.atom "false") buf .nil ∧
      DrainingErrorActions acts) ∨
    (∃ entries' active' q' acts,
      Elixir.Cordial.Machine.Syslog.«set_active/2» (.map entries) mode =
        .ok (.tuple #[.atom "ok", .map entries', acts]) ∧
      ValidMachineAt entries' (.tuple #[.atom "draining", err]) active' (.atom "false") buf q' ∧
      DeliveryActions acts) ∨
    (∃ err',
      Elixir.Cordial.Machine.Syslog.«set_active/2» (.map entries) mode =
        .ok (.tuple #[.atom "error", err'])) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", .tuple #[.atom "draining", err]] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkeys3 : Term.getMapKeys [.atom "__struct__", .atom "active", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", active, .tuple #[.atom "draining", err]] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_active, hm.h_phase, Option.bind_some, Option.getD_some]
  have hkey1 : Term.getMapKeys [.atom "__struct__"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog"] := mapLookup_getMapKeys hm.h_struct
  unfold Elixir.Cordial.Machine.Syslog.«set_active/2»
  simp only [hkeys, hkeys3]
  cases hmode : mode with
  | integer n =>
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        have hup := update_of_lookup (newV := .atom "false") hm.h_active
        rcases flush_draining_preserves
            (entries := Term.mapPut (.atom "active") (.atom "false") entries) (err := err)
            (by simp [Term.mapLookup_mapPut, hm.h_struct])
            (by simp [Term.mapLookup_mapPut, hm.h_phase])
            (mapLookup_put_same "active" _ _)
            (by simp [Term.mapLookup_mapPut, hm.h_armed])
            (by simp [Term.mapLookup_mapPut, hm.h_buf])
            (by simp [Term.mapLookup_mapPut, hm.h_q])
            trivial hm.valid_buf hm.valid_q
            (rev := Term.list [.atom "notify_passive"]) (.cons .passive .nil) with
          ⟨e', a', acts, hfl, hvm', hvacts⟩ | ⟨e', a', q', acts, hfl, hvm', hvacts⟩
        · left
          refine ⟨e', a', acts, ?_, hvm', hvacts⟩
          change _ = _
          simp only [show Term.integer (Int.ofNat 0) = Term.integer 0 from rfl,
            hkeys, Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
            hup, hfl, pure, Except.pure, bind, Except.bind]
        · right; left
          refine ⟨e', a', q', acts, ?_, hvm', hvacts⟩
          change _ = _
          simp only [show Term.integer (Int.ofNat 0) = Term.integer 0 from rfl,
            hkeys, Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
            hup, hfl, pure, Except.pure, bind, Except.bind]
      | succ k =>
        have hpos : (Int.ofNat (k + 1)) > 0 := by change ((k + 1 : Nat) : Int) > 0; omega
        obtain ⟨k', hk'pos, hmerge⟩ := merge_active_pos hm.valid_active hpos
        have hup := update_of_lookup (newV := .integer k') hm.h_active
        have hgt : Erlang.erlang.«>/2» (.integer (Int.ofNat (k + 1))) (.integer 0) = .ok Term.true := by simp
        have hnotmem : Term.isMember (.integer (Int.ofNat (k + 1))) [.atom "true", .atom "false", .atom "once"] =
            Term.false := rfl
        rcases flush_draining_preserves
            (entries := Term.mapPut (.atom "active") (.integer k') entries) (err := err)
            (by simp [Term.mapLookup_mapPut, hm.h_struct])
            (by simp [Term.mapLookup_mapPut, hm.h_phase])
            (mapLookup_put_same "active" _ _)
            (by simp [Term.mapLookup_mapPut, hm.h_armed])
            (by simp [Term.mapLookup_mapPut, hm.h_buf])
            (by simp [Term.mapLookup_mapPut, hm.h_q])
            hk'pos hm.valid_buf hm.valid_q
            (rev := .nil) .nil with
          ⟨e', a', acts, hfl, hvm', hvacts⟩ | ⟨e', a', q', acts, hfl, hvm', hvacts⟩
        · left
          refine ⟨e', a', acts, ?_, hvm', hvacts⟩
          simp only [hnotmem, Erlang.erlang.«is_integer/1», hgt, hmerge, Lynx.Except.orElse,
            Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.true, Term.false,
            Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
        · right; left
          refine ⟨e', a', q', acts, ?_, hvm', hvacts⟩
          simp only [hnotmem, Erlang.erlang.«is_integer/1», hgt, hmerge, Lynx.Except.orElse,
            Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.true, Term.false,
            Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
    | negSucc k =>
      right; right
      have hngt : Erlang.erlang.«>/2» (.integer (Int.negSucc k)) (.integer 0) = .ok Term.false := by
        simp [show ¬ (Int.negSucc k > 0) by omega]
      have hnotmem : Term.isMember (.integer (Int.negSucc k)) [.atom "true", .atom "false", .atom "once"] =
          Term.false := rfl
      refine ⟨Term.map
        [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
         (.atom "__exception__", .atom "true"),
         (.atom "reason", .atom "invalid_option"),
         (.atom "detail", .tuple #[.atom "active", .integer (Int.negSucc k)])], ?_⟩
      simp only [hkey1, hnotmem, Erlang.erlang.«is_integer/1», hngt, Lynx.Except.orElse,
        Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.true, Term.false,
        Elixir.Cordial.Error.«new/2», pure, Except.pure, bind, Except.bind]
      rfl
  | atom s =>
    by_cases hmem : s = "true" ∨ s = "false" ∨ s = "once"
    · have hva : ValidActive (.atom s) := by rcases hmem with rfl | rfl | rfl <;> trivial
      have hm_mem : Term.isMember (.atom s) [.atom "true", .atom "false", .atom "once"] = Term.true := by
        rcases hmem with rfl | rfl | rfl <;> rfl
      have hmerge := merge_active_atom hm.valid_active s
      have hup := update_of_lookup (newV := .atom s) hm.h_active
      rcases flush_draining_preserves
          (entries := Term.mapPut (.atom "active") (.atom s) entries) (err := err)
          (by simp [Term.mapLookup_mapPut, hm.h_struct])
          (by simp [Term.mapLookup_mapPut, hm.h_phase])
          (mapLookup_put_same "active" _ _)
          (by simp [Term.mapLookup_mapPut, hm.h_armed])
          (by simp [Term.mapLookup_mapPut, hm.h_buf])
          (by simp [Term.mapLookup_mapPut, hm.h_q])
          hva hm.valid_buf hm.valid_q
          (rev := .nil) .nil with
        ⟨e', a', acts, hfl, hvm', hvacts⟩ | ⟨e', a', q', acts, hfl, hvm', hvacts⟩
      · left
        refine ⟨e', a', acts, ?_, hvm', hvacts⟩
        simp only [hm_mem, hmerge, Lynx.Except.orElse, Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
          Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
      · right; left
        refine ⟨e', a', q', acts, ?_, hvm', hvacts⟩
        simp only [hm_mem, hmerge, Lynx.Except.orElse, Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
          Erlang.erlang.«is_map/1», hup, hfl, pure, Except.pure, bind, Except.bind]
    · right; right
      have h1 : s ≠ "true" := fun h => hmem (.inl h)
      have h2 : s ≠ "false" := fun h => hmem (.inr (.inl h))
      have h3 : s ≠ "once" := fun h => hmem (.inr (.inr h))
      have hnotmem : Term.isMember (.atom s) [.atom "true", .atom "false", .atom "once"] = Term.false := by
        simp [Term.isMember, Term.false, h1, h2, h3]
      refine ⟨Term.map
        [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
         (.atom "__exception__", .atom "true"),
         (.atom "reason", .atom "invalid_option"),
         (.atom "detail", .tuple #[.atom "active", .atom s])], ?_⟩
      simp only [hkey1, hnotmem, Erlang.erlang.«is_integer/1», Lynx.Except.orElse,
        Lynx.Except.andAlso, Lynx.Except.guard, Lynx.Except.tryWith, Term.false,
        Elixir.Cordial.Error.«new/2», pure, Except.pure, bind, Except.bind]
      rfl
  | _ =>
    right; right
    refine ⟨Term.map
      [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
       (.atom "__exception__", .atom "true"),
       (.atom "reason", .atom "invalid_option"),
       (.atom "detail", .tuple #[.atom "active", mode])], ?_⟩
    rw [hmode]
    have hnotmem : ∀ x, x = mode → Term.isMember x [.atom "true", .atom "false", .atom "once"] = Term.false := by
      intro x hx; subst hx; rw [hmode]; rfl
    have hnotint : ∀ x, x = mode → Erlang.erlang.«is_integer/1» x = .ok Term.false := by
      intro x hx; subst hx; rw [hmode]; rfl
    simp only [hkey1, hnotmem _ rfl, hnotint _ rfl, ← hmode, Lynx.Except.orElse, Lynx.Except.andAlso,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.false, Elixir.Cordial.Error.«new/2»,
      pure, Except.pure, bind, Except.bind]
    rfl

private theorem step_closed_preserves {entries phase active armed buf q}
    (hm : ValidMachineAt entries phase active armed buf q) :
    (∃ entries' acts,
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries) (.atom "closed") =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") active (.atom "false") buf .nil ∧
      (acts = .nil ∧ phase = .atom "closed" ∨
        acts = Term.list [.atom "notify_closed", .atom "close"])) ∨
    (∃ err,
      phase = .tuple #[.atom "draining", err] ∧
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries) (.atom "closed") =
        .ok (.tuple #[.map entries, .nil])) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Syslog.«step/2»
  rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · left
    have h1 := update_of_lookup (newV := .atom "closed") hm.h_phase
    have h2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
        (.map (Term.mapPut (.atom "phase") (.atom "closed") entries)) =
        .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) :=
      update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
    have h3 : Erlang.maps.«update/3» (.atom "queue") .nil
        (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) =
        .ok (.map (Term.mapPut (.atom "queue") .nil
          (Term.mapPut (.atom "socket_armed?") (.atom "false")
            (Term.mapPut (.atom "phase") (.atom "closed") entries)))) :=
      update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
    refine ⟨_, Term.list [.atom "notify_closed", .atom "close"], ?_, hm.close_fields, .inr rfl⟩
    simp only [hkeys]
    split
    · rename_i heq; simp at heq
    simp only [Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith,
      Term.true, h1, h2, h3, pure, Except.pure, bind, Except.bind]
  · left
    obtain ⟨harm, hq⟩ := hm.closed_invariants rfl
    subst harm; subst hq
    refine ⟨entries, .nil, ?_, hm, .inl ⟨rfl, rfl⟩⟩
    simp only [hkeys, pure, Except.pure]
  · right
    refine ⟨err, rfl, ?_⟩
    simp only [hkeys, pure, Except.pure]

private theorem step_error_preserves {entries phase active armed buf q reason}
    (hm : ValidMachineAt entries phase active armed buf q) :
    (∃ entries' acts,
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries) (.tuple #[.atom "error", reason]) =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") active (.atom "false") buf .nil ∧
      (acts = .nil ∧ phase = .atom "closed" ∨
        ∃ err, acts = Term.list [.tuple #[.atom "notify_error", err], .atom "close"])) ∨
    (∃ err,
      phase = .tuple #[.atom "draining", err] ∧
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries) (.tuple #[.atom "error", reason]) =
        .ok (.tuple #[.map entries, .nil])) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Syslog.«step/2»
  rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · left
    have h1 := update_of_lookup (newV := .atom "closed") hm.h_phase
    have h2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
        (.map (Term.mapPut (.atom "phase") (.atom "closed") entries)) =
        .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) :=
      update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
    have h3 : Erlang.maps.«update/3» (.atom "queue") .nil
        (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") entries))) =
        .ok (.map (Term.mapPut (.atom "queue") .nil
          (Term.mapPut (.atom "socket_armed?") (.atom "false")
            (Term.mapPut (.atom "phase") (.atom "closed") entries)))) :=
      update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
    let errTerm := Term.map
      [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
       (.atom "__exception__", .atom "true"),
       (.atom "reason", .atom "transport_error"),
       (.atom "detail", reason)]
    refine ⟨Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") entries)),
      Term.list [.tuple #[.atom "notify_error", errTerm], .atom "close"],
      ?_, hm.close_fields, .inr ⟨errTerm, rfl⟩⟩
    simp only [hkeys]
    split
    · rename_i heq; simp at heq
    split
    · rename_i heq; simp at heq
    simp only [errTerm, Elixir.Cordial.Error.«new/2», Erlang.erlang.«is_map/1»,
      Lynx.Except.guard, Lynx.Except.tryWith, Term.true, h1, h2, h3,
      pure, Except.pure, bind, Except.bind]
  · left
    obtain ⟨harm, hq⟩ := hm.closed_invariants rfl
    subst harm; subst hq
    refine ⟨entries, .nil, ?_, hm, .inl ⟨rfl, rfl⟩⟩
    simp only [hkeys, pure, Except.pure]
  · right
    refine ⟨err, rfl, ?_⟩
    simp only [hkeys, pure, Except.pure]

private theorem step_data_preserves {entries phase active armed buf q}
    (hm : ValidMachineAt entries phase active armed buf q)
    (cbs : List UInt8) :
    (∃ entries' active' armed' buf' q' acts,
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries)
        (.tuple #[.atom "data", bin cbs]) =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "open") active' armed' buf' q' ∧
      OpenActions acts) ∨
    (∃ entries' err active' buf' q' acts,
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries)
        (.tuple #[.atom "data", bin cbs]) =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.tuple #[.atom "draining", err]) active' (.atom "false") buf' q' ∧
      (acts = .nil ∧ phase = .tuple #[.atom "draining", err] ∨ DrainingCloseActions acts)) ∨
    (∃ entries' active' buf' acts,
      Elixir.Cordial.Machine.Syslog.«step/2» (.map entries)
        (.tuple #[.atom "data", bin cbs]) =
        .ok (.tuple #[.map entries', acts]) ∧
      ValidMachineAt entries' (.atom "closed") active' (.atom "false") buf' .nil ∧
      (acts = .nil ∧ phase = .atom "closed" ∨ ClosingErrorActions acts)) := by
  have hkeys2 : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map entries) =
      [.atom "Elixir.Cordial.Machine.Syslog", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Machine.Syslog.«step/2»
  rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · have hkeys5 :
        Term.getMapKeys
          [.atom "__struct__", .atom "active", .atom "buffer", .atom "phase", .atom "queue"]
          (.map entries) =
        [.atom "Elixir.Cordial.Machine.Syslog", active, buf, .atom "open", q] := by
      simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.pure_def, hm.h_struct, hm.h_active, hm.h_buf, hm.h_phase, hm.h_q,
        Option.bind_some, Option.getD_some]
    have hdis := update_of_lookup (newV := .atom "false") hm.h_armed
    let eDis := Term.mapPut (.atom "socket_armed?") (.atom "false") entries
    rcases buffer_feed_null_preserves hm.valid_buf cbs with
      ⟨frames, buf', hfeed, hvfr, hvbuf'⟩ | ⟨frames, err, hfeed, hvfr⟩
    · left
      obtain ⟨q2, happ, hvq2⟩ := append_list_valid hm.valid_q hvfr
      have hup_b : Erlang.maps.«update/3» (.atom "buffer") buf' (.map eDis) =
          .ok (.map (Term.mapPut (.atom "buffer") buf' eDis)) :=
        update_of_lookup (v := buf) (by simp [eDis, Term.mapLookup_mapPut, hm.h_buf])
      have hup_q : Erlang.maps.«update/3» (.atom "queue") q2 (.map (Term.mapPut (.atom "buffer") buf' eDis)) =
          .ok (.map (Term.mapPut (.atom "queue") q2 (Term.mapPut (.atom "buffer") buf' eDis))) :=
        update_of_lookup (v := q) (by simp [eDis, Term.mapLookup_mapPut, hm.h_q])
      have hm_pre : ValidMachineAt (Term.mapPut (.atom "queue") q2 (Term.mapPut (.atom "buffer") buf' eDis))
          (.atom "open") active (.atom "false") buf' q2 := {
        h_struct := by simp [eDis, Term.mapLookup_mapPut, hm.h_struct]
        h_phase := by simp [eDis, Term.mapLookup_mapPut, hm.h_phase]
        h_active := by simp [eDis, Term.mapLookup_mapPut, hm.h_active]
        h_armed := by simp [eDis, Term.mapLookup_mapPut]
        h_buf := by simp [Term.mapLookup_mapPut]
        h_q := mapLookup_put_same "queue" _ _
        valid_phase := .inl rfl
        valid_active := hm.valid_active
        valid_armed := .inr rfl
        valid_buf := hvbuf'
        valid_q := hvq2
        closed_invariants := fun h => by simp at h
        draining_invariants := fun _ h => by simp at h
        armed_invariants := fun h => by simp at h
      }
      obtain ⟨e', a', arm', q', acts, hfl, hvm', hvacts⟩ := flush_preserves hm_pre (rev := .nil) .nil
      refine ⟨e', a', arm', buf', q', acts, ?_, hvm', hvacts⟩
      simp only [hkeys2]
      split
      · rename_i heq; simp at heq
      dsimp only [bin, eDis] at hfeed hup_b hup_q hfl ⊢
      simp only [hkeys5, hdis, hfeed, happ, hup_b, hup_q, hfl, Erlang.erlang.«is_map/1»,
        Lynx.Except.guard, Lynx.Except.tryWith, Term.true, bind, Except.bind]
    · rcases hm.valid_buf with ⟨bEntries, _ibs, bMax, hbuf_eq, hbst, hbfmt, hbdata, hbmax⟩
      have hup_bclr : Erlang.maps.«update/3» (.atom "data") (bin []) (.map bEntries) =
          .ok (.map (Term.mapPut (.atom "data") (bin []) bEntries)) :=
        update_of_lookup (newV := bin []) hbdata
      let bClr : Term := .map (Term.mapPut (.atom "data") (bin []) bEntries)
      have hvbClr : ValidBuffer bClr :=
        ⟨Term.mapPut (.atom "data") (bin []) bEntries, [], bMax, rfl,
          by simp [Term.mapLookup_mapPut, hbst],
          by simp [Term.mapLookup_mapPut, hbfmt],
          mapLookup_put_same "data" _ _,
          by simp [Term.mapLookup_mapPut, hbmax]⟩
      obtain ⟨q2, happ, hvq2⟩ := append_list_valid hm.valid_q hvfr
      obtain ⟨a', rem, dacts, hdrain, hva', hvrem, hvd, _, hrem_f⟩ :=
        drain_entries_preserves hvq2 hm.valid_active (rev := .nil) .nil
      cases hrem_eq : rem with
      | nil =>
        right; right
        obtain ⟨acts, hrev, hvacts⟩ := reverse_closingErrorActions (err := err) hvd
        have hup_p : Erlang.maps.«update/3» (.atom "phase") (.atom "closed") (.map eDis) =
            .ok (.map (Term.mapPut (.atom "phase") (.atom "closed") eDis)) :=
          update_of_lookup (v := .atom "open") (by simp [eDis, Term.mapLookup_mapPut, hm.h_phase])
        have hup_a : Erlang.maps.«update/3» (.atom "active") a'
            (.map (Term.mapPut (.atom "phase") (.atom "closed") eDis)) =
            .ok (.map (Term.mapPut (.atom "active") a'
              (Term.mapPut (.atom "phase") (.atom "closed") eDis))) :=
          update_of_lookup (v := active) (by simp [eDis, Term.mapLookup_mapPut, hm.h_active])
        have hup_bm : Erlang.maps.«update/3» (.atom "buffer") bClr
            (.map (Term.mapPut (.atom "active") a'
              (Term.mapPut (.atom "phase") (.atom "closed") eDis))) =
            .ok (.map (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.atom "closed") eDis)))) :=
          update_of_lookup (v := buf) (by simp [eDis, Term.mapLookup_mapPut, hm.h_buf])
        have hup_q : Erlang.maps.«update/3» (.atom "queue") .nil
            (.map (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.atom "closed") eDis)))) =
            .ok (.map (Term.mapPut (.atom "queue") .nil
              (Term.mapPut (.atom "buffer") bClr
                (Term.mapPut (.atom "active") a'
                  (Term.mapPut (.atom "phase") (.atom "closed") eDis))))) :=
          update_of_lookup (v := q) (by simp [eDis, Term.mapLookup_mapPut, hm.h_q])
        have hm_cl : ValidMachineAt
            (Term.mapPut (.atom "queue") .nil
              (Term.mapPut (.atom "buffer") bClr
                (Term.mapPut (.atom "active") a'
                  (Term.mapPut (.atom "phase") (.atom "closed") eDis))))
            (.atom "closed") a' (.atom "false") bClr .nil := {
          h_struct := by simp [eDis, Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut]
          h_active := by simp [Term.mapLookup_mapPut]
          h_armed := by simp [eDis, Term.mapLookup_mapPut]
          h_buf := by simp [Term.mapLookup_mapPut]
          h_q := mapLookup_put_same "queue" _ _
          valid_phase := .inr (.inl rfl)
          valid_active := hva'
          valid_armed := .inr rfl
          valid_buf := hvbClr
          valid_q := trivial
          closed_invariants := fun _ => ⟨rfl, rfl⟩
          draining_invariants := fun _ h => by simp at h
          armed_invariants := fun h => by simp at h
        }
        refine ⟨Term.mapPut (.atom "queue") .nil
            (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.atom "closed") eDis))),
          a', bClr, acts, ?_, hm_cl, .inr hvacts⟩
        simp only [hkeys2]
        split
        · rename_i heq; simp at heq
        rw [hrem_eq] at hdrain
        rw [hbuf_eq] at hkeys5 hfeed
        dsimp only [bin, eDis, bClr] at hfeed happ hdrain hrev hup_bclr hup_p hup_a hup_bm hup_q ⊢
        simp only [hkeys5, hdis, hfeed, hup_bclr, happ, hdrain, hrev, hup_p, hup_a, hup_bm, hup_q,
          Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
          pure, Except.pure, bind, Except.bind]
      | cons hd' tl' =>
        right; left
        have ha'_false : a' = .atom "false" := hrem_f hd' tl' hrem_eq
        obtain ⟨acts, hrev, hvacts⟩ := reverse_drainingCloseActions hvd
        have hup_p : Erlang.maps.«update/3» (.atom "phase") (.tuple #[.atom "draining", err]) (.map eDis) =
            .ok (.map (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis)) :=
          update_of_lookup (v := .atom "open") (by simp [eDis, Term.mapLookup_mapPut, hm.h_phase])
        have hup_a : Erlang.maps.«update/3» (.atom "active") a'
            (.map (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis)) =
            .ok (.map (Term.mapPut (.atom "active") a'
              (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis))) :=
          update_of_lookup (v := active) (by simp [eDis, Term.mapLookup_mapPut, hm.h_active])
        have hup_bm : Erlang.maps.«update/3» (.atom "buffer") bClr
            (.map (Term.mapPut (.atom "active") a'
              (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis))) =
            .ok (.map (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis)))) :=
          update_of_lookup (v := buf) (by simp [eDis, Term.mapLookup_mapPut, hm.h_buf])
        have hup_q : Erlang.maps.«update/3» (.atom "queue") (.cons hd' tl')
            (.map (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis)))) =
            .ok (.map (Term.mapPut (.atom "queue") (.cons hd' tl')
              (Term.mapPut (.atom "buffer") bClr
                (Term.mapPut (.atom "active") a'
                  (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis))))) :=
          update_of_lookup (v := q) (by simp [eDis, Term.mapLookup_mapPut, hm.h_q])
        have hm_dr : ValidMachineAt
            (Term.mapPut (.atom "queue") (.cons hd' tl')
              (Term.mapPut (.atom "buffer") bClr
                (Term.mapPut (.atom "active") a'
                  (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis))))
            (.tuple #[.atom "draining", err]) a' (.atom "false") bClr (.cons hd' tl') := {
          h_struct := by simp [eDis, Term.mapLookup_mapPut, hm.h_struct]
          h_phase := by simp [Term.mapLookup_mapPut]
          h_active := by simp [Term.mapLookup_mapPut]
          h_armed := by simp [eDis, Term.mapLookup_mapPut]
          h_buf := by simp [Term.mapLookup_mapPut]
          h_q := mapLookup_put_same "queue" _ _
          valid_phase := .inr (.inr ⟨err, rfl⟩)
          valid_active := hva'
          valid_armed := .inr rfl
          valid_buf := hvbClr
          valid_q := by rw [← hrem_eq]; exact hvrem
          closed_invariants := fun h => by simp at h
          draining_invariants := fun _ _ => ⟨rfl, ha'_false, hd', tl', rfl⟩
          armed_invariants := fun h => by simp at h
        }
        refine ⟨Term.mapPut (.atom "queue") (.cons hd' tl')
            (Term.mapPut (.atom "buffer") bClr
              (Term.mapPut (.atom "active") a'
                (Term.mapPut (.atom "phase") (.tuple #[.atom "draining", err]) eDis))),
          err, a', bClr, .cons hd' tl', acts, ?_, hm_dr, .inr hvacts⟩
        simp only [hkeys2]
        split
        · rename_i heq; simp at heq
        rw [hrem_eq] at hdrain
        rw [hbuf_eq] at hkeys5 hfeed
        dsimp only [bin, eDis, bClr] at hfeed happ hdrain hrev hup_bclr hup_p hup_a hup_bm hup_q ⊢
        simp only [hkeys5, hdis, hfeed, hup_bclr, happ, hdrain, hrev, hup_p, hup_a, hup_bm, hup_q,
          Erlang.erlang.«is_map/1», Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
          pure, Except.pure, bind, Except.bind]
      | _ => rw [hrem_eq] at hvrem; cases hvrem
  · right; right
    obtain ⟨harm, hq⟩ := hm.closed_invariants rfl
    subst harm; subst hq
    refine ⟨entries, active, buf, .nil, ?_, hm, .inl ⟨rfl, rfl⟩⟩
    simp only [hkeys2, pure, Except.pure]
  · right; left
    obtain ⟨harm, _, _, _, _⟩ := hm.draining_invariants err rfl
    subst harm
    refine ⟨entries, err, active, buf, q, .nil, ?_, hm, .inl ⟨rfl, rfl⟩⟩
    simp only [hkeys2, pure, Except.pure]

-- ---------------------------------------------------------------------------
-- 6. Concurrent `Yields` / `Publishes` helpers for `Server.Syslog`
-- ---------------------------------------------------------------------------

abbrev lawDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private theorem msg_allowed (target : PID) (msg : Term) :
    syslogAllowed.receives target msg :=
  serversAllowed_single trivial

private theorem monitor_yields {self : PID} {throwing : Term → Prop} (d : Dispatcher) (target : Term) :
    Result.Yields syslogAllowed self (fun _ => True) throwing
      (Erlang.erlang.«monitor/2» d (.atom "process") target) := by
  unfold Erlang.erlang.«monitor/2» Term.monitorTarget
  split
  · exact .request (fun _ s => by cases s) (fun _ _ s => by cases s) (fun _ _ s => by cases s)
      fun _ => .ok trivial
  · exact .error fun _ h => by simp [Exception.exhaustedBy] at h
  · exact .error fun _ h => by simp [Exception.exhaustedBy] at h
  · exact .error fun _ h => by simp [Exception.exhaustedBy] at h
  · exact .error fun _ h => by simp [Exception.exhaustedBy] at h
  · exact .error fun _ h => by simp [Exception.exhaustedBy] at h
  · exact .error fun _ h => by cases h

private theorem demonitor_yields {self : PID} {throwing : Term → Prop} (d : Dispatcher) (ref : Term) :
    Result.Yields syslogAllowed self (fun _ => True) throwing
      (Erlang.erlang.«demonitor/2» d ref (Term.list [.atom "flush"])) := by
  unfold Erlang.erlang.«demonitor/2»
  cases ref with
  | reference _ =>
    exact .request (fun _ s => by cases s) (fun _ _ s => by cases s) (fun _ _ s => by cases s)
      fun _ => .ok trivial
  | _ => exact .error fun _ h => by cases h

private theorem demonitor_info_yields {self : PID} {throwing : Term → Prop} (d : Dispatcher) (ref : Term) :
    Result.Yields syslogAllowed self (fun _ => True) throwing
      (Erlang.erlang.«demonitor/2» d ref (Term.list [.atom "flush", .atom "info"])) := by
  unfold Erlang.erlang.«demonitor/2»
  cases ref with
  | reference _ =>
    exact .request (fun _ s => by cases s) (fun _ _ s => by cases s) (fun _ _ s => by cases s)
      fun _ => .ok trivial
  | _ => exact .error fun _ h => by cases h

private theorem send_if_into_yields {self : PID} {throwing : Term → Prop} (d : Dispatcher) (into msg : Term) :
    Result.Yields syslogAllowed self (fun _ => True) throwing
      (do
        let cond ← Result.ofExcept (Erlang.erlang.«/=/2» into (.atom "nil"))
        match cond with
        | .atom "false" => pure (.atom "ok")
        | .atom "true" => Erlang.erlang.«send/2» d into msg
        | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
  rcases neq_nil_bool into with ht | hf
  · simp only [ht, Term.true, Result.ofExcept_ok, Result.ok_bind]
    exact GenServer.send_yields d into msg fun t => msg_allowed t msg
  · simp only [hf, Term.false, Result.ofExcept_ok, Result.ok_bind]
    exact .ok trivial

private theorem apply_direct_close (depth : Nat) (sock : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.SyslogServerLawDirectTransport")
      (.atom "close") (Term.list [sock]) : Except Exception Term) = .ok (.atom "ok") := by
  cases depth <;> rfl

private theorem apply_direct_setopts (depth : Nat) (sock opts : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.SyslogServerLawDirectTransport")
      (.atom "setopts") (Term.list [sock, opts]) : Except Exception Term) =
      Elixir.Cordial.SyslogServerLawDirectTransport.«setopts/2» sock opts := by
  cases depth <;> rfl

private theorem apply_direct_handle_msg (depth : Nat) (msg sock : Term) :
    (Erlang.erlang.«apply/3» (lawDispatch depth)
      (.atom "Elixir.Cordial.SyslogServerLawDirectTransport")
      (.atom "handle_msg") (Term.list [msg, sock]) : Except Exception Term) =
      Elixir.Cordial.SyslogServerLawDirectTransport.«handle_msg/2» msg sock := by
  cases depth <;> rfl

private theorem arm_socket_eval (depth : Nat) (sock : Term) :
    Elixir.Cordial.Server.Helpers.«arm_socket/2» (lawDispatch depth)
      (.atom "Elixir.Cordial.SyslogServerLawDirectTransport") sock = .ok (.atom "ok") ∨
    ∃ err,
      Elixir.Cordial.Server.Helpers.«arm_socket/2» (lawDispatch depth)
        (.atom "Elixir.Cordial.SyslogServerLawDirectTransport") sock =
        .ok (.tuple #[.atom "error", err]) ∧
      (err = Term.map
        [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
         (.atom "__exception__", .atom "true"),
         (.atom "reason", .atom "closed"),
         (.atom "detail", .atom "nil")]) := by
  unfold Elixir.Cordial.Server.Helpers.«arm_socket/2»
  rw [apply_direct_setopts]
  unfold Elixir.Cordial.SyslogServerLawDirectTransport.«setopts/2»
  cases sock with
  | atom s =>
    by_cases h : s = "direct_sock"
    · subst h; left; rfl
    · right
      refine ⟨_, ?_, rfl⟩
      simp [h, Elixir.Cordial.Server.Helpers.«transport_error/1»,
        Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»]
  | _ =>
    right
    refine ⟨_, ?_, rfl⟩
    simp [Elixir.Cordial.Server.Helpers.«transport_error/1»,
      Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»]

private theorem parse_setopts_total (opts prev : Term) :
    (∃ mode, Elixir.Cordial.Server.Syslog.«parse_setopts/2» opts prev = .ok (.tuple #[.atom "ok", mode]) ∧
      (mode = prev ∨ ∃ m, mode = .tuple #[.atom "set", m])) ∨
    (∃ err, Elixir.Cordial.Server.Syslog.«parse_setopts/2» opts prev = .ok (.tuple #[.atom "error", err])) := by
  induction opts generalizing prev with
  | nil => left; exact ⟨prev, rfl, .inl rfl⟩
  | cons hd tl _ ih =>
    unfold Elixir.Cordial.Server.Syslog.«parse_setopts/2»
    cases hd with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => right; exact ⟨_, rfl⟩
      | cons k r1 =>
        cases k with
        | atom ks =>
          by_cases hk : ks = "active"
          · subst hk
            cases r1 with
            | nil => right; exact ⟨_, rfl⟩
            | cons mode r2 =>
              cases r2 with
              | nil =>
                have hva : Elixir.Cordial.Server.Syslog.«valid_active?/1» mode = .ok Term.true ∨
                    Elixir.Cordial.Server.Syslog.«valid_active?/1» mode = .ok Term.false := by
                  unfold Elixir.Cordial.Server.Syslog.«valid_active?/1»
                  cases mode with
                  | atom s =>
                    by_cases h1 : s = "true"
                    · subst h1; left; rfl
                    · by_cases h2 : s = "false"
                      · subst h2; left; rfl
                      · by_cases h3 : s = "once"
                        · subst h3; left; rfl
                        · right
                          simp [h1, h2, h3, Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
                  | integer n =>
                    by_cases h0 : n ≥ 0
                    · left
                      have hge : Erlang.erlang.«>=/2» (.integer n) (.integer 0) = .ok Term.true := by simp [h0]
                      simp [Erlang.erlang.«is_integer/1», hge, Lynx.Except.andAlso, Term.true]
                    · right
                      have hge : Erlang.erlang.«>=/2» (.integer n) (.integer 0) = .ok Term.false := by simp [h0]
                      simp [Erlang.erlang.«is_integer/1», hge, Lynx.Except.andAlso, Term.false]
                  | _ =>
                    right
                    simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.false]
                rcases hva with ht | hf
                · simp only [ht, Term.isMember, Lynx.Except.guard, Lynx.Except.tryWith, Term.true,
                    bind, Except.bind]
                  rcases ih (.tuple #[.atom "set", mode]) with ⟨m', hm', hcase⟩ | ⟨err, herr⟩
                  · left
                    refine ⟨m', hm', ?_⟩
                    rcases hcase with rfl | hset
                    · exact .inr ⟨mode, rfl⟩
                    · exact .inr hset
                  · right; exact ⟨err, herr⟩
                · right
                  have hmf : Term.isMember (.atom "false") [.atom "false", .atom "nil"] = Term.true := rfl
                  refine ⟨Term.map
                    [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                     (.atom "__exception__", .atom "true"),
                     (.atom "reason", .atom "invalid_option"),
                     (.atom "detail", .tuple #[.atom "active", mode])], ?_⟩
                  simp only [hf, hmf, Lynx.Except.guard, Lynx.Except.tryWith, Term.false,
                    Elixir.Cordial.Error.«new/2», pure, Except.pure, bind, Except.bind]
                  rfl
              | cons _ _ => right; exact ⟨_, rfl⟩
          · right
            refine ⟨Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
               (.atom "__exception__", .atom "true"),
               (.atom "reason", .atom "invalid_option"),
               (.atom "detail", .tuple ⟨.atom ks :: r1⟩)], ?_⟩
            simp [hk, Elixir.Cordial.Error.«new/2»]
        | _ => right; exact ⟨_, rfl⟩
    | _ => right; exact ⟨_, rfl⟩
  | _ => right; exact ⟨_, rfl⟩

private theorem demonitor_consumer_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«demonitor_consumer/1» (lawDispatch depth) st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "into_mon"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", intoMon] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_into_mon, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«demonitor_consumer/1»
  simp only [hkeys]
  split
  · simp only [pure]
    exact .ok hs.toValid
  · refine (demonitor_yields (lawDispatch depth) intoMon).bind fun _ _ => ?_
    have hup := update_of_lookup (newV := .atom "nil") hs.h_into_mon
    simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
      hup, Term.true]
    exact .ok hs.update_into_mon.toValid

private theorem demonitor_opener_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«demonitor_opener/1» (lawDispatch depth) st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  rcases hs.h_opener with ⟨opener, hopener⟩
  rcases hs.h_opener_mon with ⟨openerMon, hopenerMon⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "opener_mon"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", openerMon] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hopenerMon, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«demonitor_opener/1»
  simp only [hkeys]
  split
  · simp only [pure]
    exact .ok hs.toValid
  · refine (demonitor_yields (lawDispatch depth) openerMon).bind fun _ _ => ?_
    have hup1 := update_of_lookup (newV := .atom "nil") hopener
    have hup2 : Erlang.maps.«update/3» (.atom "opener_mon") (.atom "nil")
        (.map (Term.mapPut (.atom "opener") (.atom "nil") entries)) =
        .ok (.map (Term.mapPut (.atom "opener_mon") (.atom "nil")
          (Term.mapPut (.atom "opener") (.atom "nil") entries))) :=
      update_of_lookup (v := openerMon) (by simp [Term.mapLookup_mapPut, hopenerMon])
    simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
      Result.ok_bind, hup1, hup2, Term.true]
    exact .ok hs.clear_opener.toValid

private theorem release_opener_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries phase active armed buf q}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    Result.Yields syslogAllowed self
      (fun res => ∃ entries',
        (res = .tuple #[.atom "ok", .map entries'] ∨
         res = .tuple #[.atom "opener_down", .map entries']) ∧
        ValidStateAt entries' sock into intoMon tag mEntries phase active armed buf q)
      throwing
      (Elixir.Cordial.Server.Syslog.«release_opener/1» (lawDispatch depth) (.map entries)) := by
  rcases hs.h_opener with ⟨opener, hopener⟩
  rcases hs.h_opener_mon with ⟨openerMon, hopenerMon⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "opener_mon"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", openerMon] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hopenerMon, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«release_opener/1»
  simp only [hkeys]
  split
  · simp only [pure]
    exact .ok ⟨entries, .inl rfl, hs⟩
  · have hup1 := update_of_lookup (newV := .atom "nil") hopener
    have hup2 : Erlang.maps.«update/3» (.atom "opener_mon") (.atom "nil")
        (.map (Term.mapPut (.atom "opener") (.atom "nil") entries)) =
        .ok (.map (Term.mapPut (.atom "opener_mon") (.atom "nil")
          (Term.mapPut (.atom "opener") (.atom "nil") entries))) :=
      update_of_lookup (v := openerMon) (by simp [Term.mapLookup_mapPut, hopenerMon])
    simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
      Result.ok_bind, hup1, hup2, Term.true]
    refine (demonitor_info_yields (lawDispatch depth) openerMon).bind fun val _ => ?_
    split
    · exact .ok ⟨_, .inr rfl, hs.clear_opener⟩
    · exact .ok ⟨_, .inl rfl, hs.clear_opener⟩

private theorem ensure_consumer_monitored_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries phase active armed buf q callerPid}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    Result.Yields syslogAllowed self
      (fun st' => ∃ entries' into' mon',
        st' = .map entries' ∧
        ValidStateAt entries' sock into' mon' tag mEntries phase active armed buf q)
      throwing
      (Elixir.Cordial.Server.Syslog.«ensure_consumer_monitored/2» (lawDispatch depth)
        (.map entries) callerPid) := by
  unfold Elixir.Cordial.Server.Syslog.«ensure_consumer_monitored/2»
  cases callerPid with
  | pid p =>
    have hkeys : Term.getMapKeys [.atom "__struct__", .atom "into"] (.map entries) =
        [.atom "Elixir.Cordial.Server.Syslog", into] := by
      simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.pure_def, hs.h_struct, hs.h_into, Option.bind_some, Option.getD_some]
    simp only [hkeys]
    split
    · refine (monitor_yields (lawDispatch depth) (.pid p)).bind fun mon _ => ?_
      have hup1 := update_of_lookup (newV := .pid p) hs.h_into
      have hup2 : Erlang.maps.«update/3» (.atom "into_mon") mon
          (.map (Term.mapPut (.atom "into") (.pid p) entries)) =
          .ok (.map (Term.mapPut (.atom "into_mon") mon (Term.mapPut (.atom "into") (.pid p) entries))) :=
        update_of_lookup (v := intoMon) (by simp [Term.mapLookup_mapPut, hs.h_into_mon])
      simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
        Result.ok_bind, hup1, hup2, Term.true]
      exact .ok ⟨_, .pid p, mon, rfl, hs.update_into⟩
    · simp only [pure]
      exact .ok ⟨entries, into, intoMon, rfl, hs⟩
  | _ =>
    exact .ok ⟨entries, into, intoMon, rfl, hs⟩

private theorem close_socket_after_machine_non_open {depth : Nat}
    {entries sock into intoMon tag mEntries phase active buf q}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hm : ValidMachineAt mEntries phase active (.atom "false") buf q)
    (hnotopen : phase ≠ .atom "open") :
    ∃ e', Elixir.Cordial.Server.Syslog.«close_socket/1» (lawDispatch depth) (.map entries) = .ok (.map e') ∧
      ValidStateAt e' (.atom "nil") into intoMon tag mEntries phase active (.atom "false") buf q := by
  unfold Elixir.Cordial.Server.Syslog.«close_socket/1»
  have hks2 : Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, h_struct, h_sock, Option.bind_some, Option.getD_some]
  by_cases hnil : sock = .atom "nil"
  · subst hnil
    refine ⟨entries, by simp only [hks2, pure, Except.pure], {
      h_struct, h_transport, h_sock, h_into, h_into_mon, h_opener, h_opener_mon, h_tag, h_mach
      valid_mach := hm
      closed_nil_sock := fun _ => rfl
      draining_nil_sock := fun _ _ => rfl
      nil_sock_unarmed := fun _ => rfl
      open_nil_sock_empty_queue := fun h _ => absurd h hnotopen
    }⟩
  · have hks3 : Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "transport"] (.map entries) =
        [.atom "Elixir.Cordial.Server.Syslog", sock, .atom "Elixir.Cordial.SyslogServerLawDirectTransport"] := by
      simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.pure_def, h_struct, h_sock, h_transport, Option.bind_some, Option.getD_some]
    have hupS := update_of_lookup (newV := .atom "nil") h_sock
    refine ⟨Term.mapPut (.atom "socket") (.atom "nil") entries, ?_, {
      h_struct := by simp [Term.mapLookup_mapPut, h_struct]
      h_transport := by simp [Term.mapLookup_mapPut, h_transport]
      h_sock := mapLookup_put_same "socket" _ _
      h_into := by simp [Term.mapLookup_mapPut, h_into]
      h_into_mon := by simp [Term.mapLookup_mapPut, h_into_mon]
      h_opener := by
        rcases h_opener with ⟨o, ho⟩
        exact ⟨o, by simp [Term.mapLookup_mapPut, ho]⟩
      h_opener_mon := by
        rcases h_opener_mon with ⟨om, hom⟩
        exact ⟨om, by simp [Term.mapLookup_mapPut, hom]⟩
      h_tag := by simp [Term.mapLookup_mapPut, h_tag]
      h_mach := by simp [Term.mapLookup_mapPut, h_mach]
      valid_mach := hm
      closed_nil_sock := fun _ => rfl
      draining_nil_sock := fun _ _ => rfl
      nil_sock_unarmed := fun _ => rfl
      open_nil_sock_empty_queue := fun h _ => absurd h hnotopen
    }⟩
    simp only [hks2]
    split
    · rename_i heq; simp only [List.cons.injEq, and_true, true_and] at heq; exact absurd heq hnil
    · simp only [hks3, Erlang.erlang.«is_map/1»,
        Lynx.Except.guard, Lynx.Except.tryWith, Term.true, hupS, bind, Except.bind]
      rw [apply_direct_close]
      rfl

private theorem close_socket_after_machine_closed {depth : Nat}
    {entries sock into intoMon tag mEntries active buf}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmCl : ValidMachineAt mEntries (.atom "closed") active (.atom "false") buf .nil) :
    ∃ e', Elixir.Cordial.Server.Syslog.«close_socket/1» (lawDispatch depth) (.map entries) = .ok (.map e') ∧
      ValidStateAt e' (.atom "nil") into intoMon tag mEntries (.atom "closed") active (.atom "false") buf .nil :=
  close_socket_after_machine_non_open h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon
    h_tag h_mach hmCl (by simp)

private theorem close_silently_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«close_silently/1» (lawDispatch depth) st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hm := hs.valid_mach
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have h1 := update_of_lookup (newV := .atom "closed") hm.h_phase
  have h2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
      (.map (Term.mapPut (.atom "phase") (.atom "closed") mEntries)) =
      .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) :=
    update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
  have h3 : Erlang.maps.«update/3» (.atom "queue") .nil
      (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) =
      .ok (.map (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") mEntries)))) :=
    update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  let mClosed := Term.mapPut (.atom "queue") .nil
    (Term.mapPut (.atom "socket_armed?") (.atom "false")
      (Term.mapPut (.atom "phase") (.atom "closed") mEntries))
  have hupM := update_of_lookup (newV := .map mClosed) hs.h_mach
  let sMid := Term.mapPut (.atom "machine") (.map mClosed) entries
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
    (mEntries := mClosed) (active := active) (buf := buf)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
    (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
    (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
    (by simp [sMid, Term.mapLookup_mapPut])
    hm.close_fields
  unfold Elixir.Cordial.Server.Syslog.«close_silently/1»
  simp only [hkeys, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
    Result.ok_bind, h1, h2, h3, Term.true]
  dsimp only [mClosed, sMid] at hupM hcs_eq ⊢
  simp only [hupM, Result.ofExcept_ok, Result.ok_bind]
  simp only [hcs_eq, Result.ofExcept_ok, Result.ok_bind]
  refine (demonitor_consumer_yields hs'.toValid).bind fun st1 hst1 => ?_
  exact demonitor_opener_yields hst1

private theorem close_with_error_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {st err : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«close_with_error/2» (lawDispatch depth) st err) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hm := hs.valid_mach
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "machine", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, .map mEntries, tag] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_into, hs.h_mach, hs.h_tag, Option.bind_some, Option.getD_some]
  have h1 := update_of_lookup (newV := .atom "closed") hm.h_phase
  have h2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
      (.map (Term.mapPut (.atom "phase") (.atom "closed") mEntries)) =
      .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) :=
    update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
  have h3 : Erlang.maps.«update/3» (.atom "queue") .nil
      (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) =
      .ok (.map (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") mEntries)))) :=
    update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  let mClosed := Term.mapPut (.atom "queue") .nil
    (Term.mapPut (.atom "socket_armed?") (.atom "false")
      (Term.mapPut (.atom "phase") (.atom "closed") mEntries))
  have hupM := update_of_lookup (newV := .map mClosed) hs.h_mach
  let sMid := Term.mapPut (.atom "machine") (.map mClosed) entries
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
    (mEntries := mClosed) (active := active) (buf := buf)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
    (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
    (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
    (mapLookup_put_same "machine" _ _)
    hm.close_fields
  unfold Elixir.Cordial.Server.Syslog.«close_with_error/2»
  simp only [hkeys, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
    Result.ok_bind, h1, h2, h3, Term.true]
  refine (send_if_into_yields (lawDispatch depth) into
    (.tuple #[tag, .tuple #[.atom "error", err]])).bind fun _ _ => ?_
  dsimp only [mClosed, sMid] at hupM hcs_eq ⊢
  simp only [Result.ofExcept_ok, Result.ok_bind, hupM, hcs_eq]
  exact demonitor_consumer_yields hs'.toValid

private theorem close_on_consumer_down_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries phase active armed buf q}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«close_on_consumer_down/1» (lawDispatch depth) (.map entries)) := by
  have hm := hs.valid_mach
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have h1 := update_of_lookup (newV := .atom "closed") hm.h_phase
  have h2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
      (.map (Term.mapPut (.atom "phase") (.atom "closed") mEntries)) =
      .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) :=
    update_of_lookup (v := armed) (by simp [Term.mapLookup_mapPut, hm.h_armed])
  have h3 : Erlang.maps.«update/3» (.atom "queue") .nil
      (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
        (Term.mapPut (.atom "phase") (.atom "closed") mEntries))) =
      .ok (.map (Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") mEntries)))) :=
    update_of_lookup (v := q) (by simp [Term.mapLookup_mapPut, hm.h_q])
  let mClosed := Term.mapPut (.atom "queue") .nil
    (Term.mapPut (.atom "socket_armed?") (.atom "false")
      (Term.mapPut (.atom "phase") (.atom "closed") mEntries))
  have hupM := update_of_lookup (newV := .map mClosed) hs.h_mach
  have hupMon : Erlang.maps.«update/3» (.atom "into_mon") (.atom "nil")
      (.map (Term.mapPut (.atom "machine") (.map mClosed) entries)) =
      .ok (.map (Term.mapPut (.atom "into_mon") (.atom "nil")
        (Term.mapPut (.atom "machine") (.map mClosed) entries))) :=
    update_of_lookup (v := intoMon) (by simp [Term.mapLookup_mapPut, hs.h_into_mon])
  let sMid := Term.mapPut (.atom "into_mon") (.atom "nil")
    (Term.mapPut (.atom "machine") (.map mClosed) entries)
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    (entries := sMid) (sock := sock) (into := into) (intoMon := .atom "nil") (tag := tag)
    (mEntries := mClosed) (active := active) (buf := buf)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
    (by simp [sMid, Term.mapLookup_mapPut])
    (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
    (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
    (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
    (by simp [sMid, Term.mapLookup_mapPut])
    hm.close_fields
  unfold Elixir.Cordial.Server.Syslog.«close_on_consumer_down/1»
  simp only [hkeys, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok, Result.ofExcept_ok,
    Result.ok_bind, h1, h2, h3, Term.true]
  dsimp only [mClosed, sMid] at hupM hupMon hcs_eq ⊢
  simp only [hupM, hupMon, hcs_eq, Result.ofExcept_ok, Result.ok_bind]
  exact demonitor_opener_yields hs'.toValid

private theorem execute_terminal_closed_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries active buf}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmCl : ValidMachineAt mEntries (.atom "closed") active (.atom "false") buf .nil) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2» (lawDispatch depth)
        (Term.list [.atom "notify_closed", .atom "close"]) (.map entries)) := by
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, h_struct, h_into, h_tag]
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon h_tag h_mach hmCl
  unfold Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2»
  dsimp only [Term.list]
  simp only [hks3]
  refine (send_if_into_yields (lawDispatch depth) into (.tuple #[tag, .atom "closed"])).bind fun _ _ => ?_
  unfold Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2»
  split
  · rename_i heq; simp at heq
  simp only [hcs_eq, Result.ofExcept_ok, Result.ok_bind]
  unfold Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2»
  exact .ok ⟨.map e', rfl, hs'.toValid⟩

private theorem close_with_closed_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self ValidState throwing
      (Elixir.Cordial.Server.Syslog.«close_with_closed/1» (lawDispatch depth) st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«close_with_closed/1»
  rcases step_closed_preserves hs.valid_mach with
    ⟨mCl, acts, hstep, hmCl, hacts⟩ | ⟨err, rfl, hstep⟩
  · have hupM := update_of_lookup (newV := .map mCl) hs.h_mach
    let sMid := Term.mapPut (.atom "machine") (.map mCl) entries
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    rcases hacts with ⟨rfl, rfl⟩ | rfl
    · have hsock : sock = .atom "nil" := hs.closed_nil_sock rfl
      subst hsock
      have hsMid : ValidStateAt sMid (.atom "nil") into intoMon tag mCl (.atom "closed") active (.atom "false") buf .nil := {
        h_struct := by simp [sMid, Term.mapLookup_mapPut, hs.h_struct]
        h_transport := by simp [sMid, Term.mapLookup_mapPut, hs.h_transport]
        h_sock := by simp [sMid, Term.mapLookup_mapPut, hs.h_sock]
        h_into := by simp [sMid, Term.mapLookup_mapPut, hs.h_into]
        h_into_mon := by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon]
        h_opener := by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩
        h_opener_mon := by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩
        h_tag := by simp [sMid, Term.mapLookup_mapPut, hs.h_tag]
        h_mach := mapLookup_put_same "machine" _ _
        valid_mach := hmCl
        closed_nil_sock := fun _ => rfl
        draining_nil_sock := fun _ _ => rfl
        nil_sock_unarmed := fun _ => rfl
        open_nil_sock_empty_queue := fun _ _ => rfl
      }
      simp only [Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2», pure, Result.ok_bind]
      exact demonitor_consumer_yields hsMid.toValid
    · refine (execute_terminal_closed_yields (depth := depth)
        (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
        (mEntries := mCl) (active := active) (buf := buf)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
        (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
        (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
        (mapLookup_put_same "machine" _ _)
        hmCl).bind fun res hres => ?_
      rcases hres with ⟨st', rfl, hst'⟩
      exact demonitor_consumer_yields hst'
  · have hsock : sock = .atom "nil" := hs.draining_nil_sock err rfl
    obtain ⟨harm, _, _, _, _⟩ := hs.valid_mach.draining_invariants err rfl
    subst hsock
    subst harm
    have hupM := update_of_lookup (newV := .map mEntries) hs.h_mach
    have hsMid := hs.update_machine_non_open_nil_sock hs.valid_mach (by simp)
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    simp only [Elixir.Cordial.Server.Syslog.«execute_terminal_actions/2», pure, Result.ok_bind]
    exact demonitor_consumer_yields hsMid.toValid

private theorem execute_open_actions_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {acts st : Term} (hacts : OpenActions acts) (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (fun res =>
        (∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') ∨
        (∃ err st', res = .tuple #[.atom "stop_error", err, st'] ∧ ValidState st'))
      throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts st) := by
  induction acts with
  | nil =>
    exact .ok (.inl ⟨st, rfl, hs⟩)
  | cons a rest _ ih =>
    obtain ⟨ha, hrest⟩ := hacts
    rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
    have hks_it : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
        [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
      simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.pure_def, hs.h_struct, hs.h_into, hs.h_tag, Option.bind_some, Option.getD_some]
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    cases a with
    | tuple arr =>
      rcases arr with ⟨xs⟩
      cases xs with
      | nil => cases ha
      | cons k r1 =>
        cases k with
        | atom ks =>
          by_cases hk : ks = "deliver"
          · subst hk
            cases r1 with
            | nil => cases ha
            | cons entry r2 =>
              cases r2 with
              | nil =>
                simp only [hks_it]
                refine (send_if_into_yields (lawDispatch depth) into
                  (.tuple #[tag, .tuple #[.atom "syslog", entry]])).bind fun _ _ => ?_
                exact ih hrest
              | cons _ _ => cases ha
          · simp [OpenAction, hk] at ha
        | _ => cases ha
    | atom s =>
      by_cases h1 : s = "notify_passive"
      · subst h1
        simp only [hks_it]
        refine (send_if_into_yields (lawDispatch depth) into
          (.tuple #[tag, .atom "passive"])).bind fun _ _ => ?_
        exact ih hrest
      · by_cases h2 : s = "pull_socket"
        · subst h2
          split
          · rename_i heq; simp at heq
          have hks_s : Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
              [.atom "Elixir.Cordial.Server.Syslog", sock] := by
            simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
              Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
          by_cases hnil : sock = .atom "nil"
          · subst hnil
            simp only [hks_s]
            refine (close_with_closed_yields hs.toValid).bind fun cl hcl => ?_
            simp only [Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»]
            exact .ok (.inr ⟨_, cl, rfl, hcl⟩)
          · have hks_st : Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "transport"] (.map entries) =
                [.atom "Elixir.Cordial.Server.Syslog", sock, .atom "Elixir.Cordial.SyslogServerLawDirectTransport"] := by
              simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.pure_def, hs.h_struct, hs.h_sock, hs.h_transport, Option.bind_some, Option.getD_some]
            simp only [hks_s]
            split
            · exfalso; simp_all
            · split
              · exfalso; simp_all
              · simp only [hks_st]
                rcases arm_socket_eval depth sock with hok | ⟨err, herr, rfl⟩
                · simp only [hok, Result.ofExcept_ok, Result.ok_bind]
                  exact ih hrest
                · simp only [herr, Result.ofExcept_ok, Result.ok_bind]
                  have hkm : Term.getMapKeys [.atom "__struct__", .atom "reason"]
                      (Term.map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                                 (.atom "__exception__", .atom "true"),
                                 (.atom "reason", .atom "closed"),
                                 (.atom "detail", .atom "nil")]) =
                      [.atom "Elixir.Cordial.Error", .atom "closed"] := rfl
                  simp only [hkm]
                  refine (close_with_closed_yields hs.toValid).bind fun cl hcl => ?_
                  exact .ok (.inr ⟨_, cl, rfl, hcl⟩)
        · simp [OpenAction, h1, h2] at ha
    | _ => cases ha
  | _ => cases hacts

private theorem activate_socket_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries into intoMon tag mEntries active buf sock}
    (hs : ValidStateAt entries (.atom "nil") into intoMon tag mEntries (.atom "open") active (.atom "false") buf .nil)
    (hnonil : sock ≠ .atom "nil") :
    Result.Yields syslogAllowed self
      (fun res =>
        (∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') ∨
        (∃ err st', res = .tuple #[.atom "error", err, st'] ∧ ValidState st'))
      throwing
      (Elixir.Cordial.Server.Syslog.«activate_socket/2» (lawDispatch depth) (.map entries) sock) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine", .atom "transport"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries, .atom "Elixir.Cordial.SyslogServerLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, hs.h_transport, Option.bind_some, Option.getD_some]
  obtain ⟨m', a', arm', acts, hinit, hm', hacts⟩ := init_machine_preserves hs.valid_mach
  have hupS := update_of_lookup (newV := sock) hs.h_sock
  have hupM : Erlang.maps.«update/3» (.atom "machine") (.map m')
      (.map (Term.mapPut (.atom "socket") sock entries)) =
      .ok (.map (Term.mapPut (.atom "machine") (.map m') (Term.mapPut (.atom "socket") sock entries))) :=
    update_of_lookup (v := .map mEntries) (by simp [Term.mapLookup_mapPut, hs.h_mach])
  let sNext := Term.mapPut (.atom "machine") (.map m') (Term.mapPut (.atom "socket") sock entries)
  have hsNext : ValidStateAt sNext sock into intoMon tag m' (.atom "open") a' arm' buf .nil := {
    h_struct := by simp [sNext, Term.mapLookup_mapPut, hs.h_struct]
    h_transport := by simp [sNext, Term.mapLookup_mapPut, hs.h_transport]
    h_sock := by simp [sNext, Term.mapLookup_mapPut]
    h_into := by simp [sNext, Term.mapLookup_mapPut, hs.h_into]
    h_into_mon := by simp [sNext, Term.mapLookup_mapPut, hs.h_into_mon]
    h_opener := by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sNext, Term.mapLookup_mapPut, ho]⟩
    h_opener_mon := by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sNext, Term.mapLookup_mapPut, hom]⟩
    h_tag := by simp [sNext, Term.mapLookup_mapPut, hs.h_tag]
    h_mach := mapLookup_put_same "machine" _ _
    valid_mach := hm'
    closed_nil_sock := fun h => by simp at h
    draining_nil_sock := fun _ h => by simp at h
    nil_sock_unarmed := fun h => absurd h hnonil
    open_nil_sock_empty_queue := fun _ _ => rfl
  }
  unfold Elixir.Cordial.Server.Syslog.«activate_socket/2»
  simp only [hkeys, hinit, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
    Result.ofExcept_ok, Result.ok_bind, hupS, hupM, Term.true]
  rcases hacts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold Elixir.Cordial.Server.Syslog.«execute_init_actions/3»
    exact .ok (.inl ⟨.map sNext, rfl, hsNext.toValid⟩)
  · unfold Elixir.Cordial.Server.Syslog.«execute_init_actions/3»
    rcases arm_socket_eval depth sock with hok | ⟨err, herr, rfl⟩
    · simp only [hok, Except.bind, bind]
      unfold Elixir.Cordial.Server.Syslog.«execute_init_actions/3»
      simp only [pure, Except.pure, Result.ofExcept_ok]
      exact .ok (.inl ⟨.map sNext, rfl, hsNext.toValid⟩)
    · have hupNil : Erlang.maps.«update/3» (.atom "socket") (.atom "nil") (.map sNext) =
          .ok (.map (Term.mapPut (.atom "socket") (.atom "nil") sNext)) :=
        update_of_lookup (v := sock) (by simp [sNext, Term.mapLookup_mapPut])
      simp only [herr, Except.bind, bind, pure, Except.pure, Result.ofExcept_ok]
      rw [apply_direct_close]
      simp only [Result.ofExcept_ok]
      dsimp only [sNext] at hupNil ⊢
      simp only [hupNil, Result.ofExcept_ok]
      let sNil := Term.mapPut (.atom "socket") (.atom "nil") sNext
      have hkeys_m : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map sNil) =
          [.atom "Elixir.Cordial.Server.Syslog", .map m'] := by
        simp [sNil, sNext, Term.getMapKeys_map, Term.mapLookup_mapPut, hs.h_struct]
      have hc1 := update_of_lookup (newV := .atom "closed") hm'.h_phase
      have hc2 : Erlang.maps.«update/3» (.atom "socket_armed?") (.atom "false")
          (.map (Term.mapPut (.atom "phase") (.atom "closed") m')) =
          .ok (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
            (Term.mapPut (.atom "phase") (.atom "closed") m'))) :=
        update_of_lookup (v := .atom "true") (by simp [Term.mapLookup_mapPut, hm'.h_armed])
      have hc3 : Erlang.maps.«update/3» (.atom "queue") .nil
          (.map (Term.mapPut (.atom "socket_armed?") (.atom "false")
            (Term.mapPut (.atom "phase") (.atom "closed") m'))) =
          .ok (.map (Term.mapPut (.atom "queue") .nil
            (Term.mapPut (.atom "socket_armed?") (.atom "false")
              (Term.mapPut (.atom "phase") (.atom "closed") m')))) :=
        update_of_lookup (v := .nil) (by simp [Term.mapLookup_mapPut, hm'.h_q])
      let mCl := Term.mapPut (.atom "queue") .nil
        (Term.mapPut (.atom "socket_armed?") (.atom "false")
          (Term.mapPut (.atom "phase") (.atom "closed") m'))
      have hupMCl : Erlang.maps.«update/3» (.atom "machine") (.map mCl) (.map sNil) =
          .ok (.map (Term.mapPut (.atom "machine") (.map mCl) sNil)) :=
        update_of_lookup (v := .map m') (by simp [sNil, sNext, Term.mapLookup_mapPut])
      let sCl := Term.mapPut (.atom "machine") (.map mCl) sNil
      have hcsNil : Elixir.Cordial.Server.Syslog.«close_socket/1» (lawDispatch depth) (.map sCl) =
          .ok (.map sCl) := by
        unfold Elixir.Cordial.Server.Syslog.«close_socket/1»
        have hks : Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map sCl) =
            [.atom "Elixir.Cordial.Server.Syslog", .atom "nil"] := by
          simp [sCl, sNil, sNext, Term.getMapKeys_map, Term.mapLookup_mapPut, hs.h_struct]
        simp only [hks, pure, Except.pure]
      have hsCl : ValidStateAt sCl (.atom "nil") into intoMon tag mCl (.atom "closed") a' (.atom "false") buf .nil := {
        h_struct := by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hs.h_struct]
        h_transport := by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hs.h_transport]
        h_sock := by simp [sCl, sNil, Term.mapLookup_mapPut]
        h_into := by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hs.h_into]
        h_into_mon := by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hs.h_into_mon]
        h_opener := by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, ho]⟩
        h_opener_mon := by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hom]⟩
        h_tag := by simp [sCl, sNil, sNext, Term.mapLookup_mapPut, hs.h_tag]
        h_mach := mapLookup_put_same "machine" _ _
        valid_mach := hm'.close_fields
        closed_nil_sock := fun _ => rfl
        draining_nil_sock := fun _ _ => rfl
        nil_sock_unarmed := fun _ => rfl
        open_nil_sock_empty_queue := fun _ _ => rfl
      }
      unfold Elixir.Cordial.Server.Syslog.«close_silently/1»
      dsimp only [sNil, sNext, mCl, sCl] at hkeys_m hupMCl hcsNil ⊢
      simp only [hkeys_m, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
        Result.ofExcept_ok, hc1, hc2, hc3, hupMCl, hcsNil, Term.true,
        Result.bind, bind]
      refine ((demonitor_consumer_yields hsCl.toValid).bind fun st1 hst1 =>
        demonitor_opener_yields hst1).bind fun st' hst' => ?_
      exact .ok (.inr ⟨_, st', rfl, hst'⟩)

private theorem finish_step_ok_yields {depth : Nat} {self : PID} {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (do
        let m ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
              (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              match (generalizing := false) st with
              | lynxMap =>
                match Term.getMapKeys [.atom "machine"] lynxMap with
                | [v] => pure v
                | _ => lynxMatchNext ())
            (fun _ =>
              match (generalizing := false) st with
              | v => do
                let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "machine"))
                match r with
                | .tuple ⟨[.atom "ok", x]⟩ => pure x
                | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                | x => .error (.error (.tuple #[.atom "case_clause", x])))
        let ph ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
              (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              match (generalizing := false) m with
              | lynxMap =>
                match Term.getMapKeys [.atom "phase"] lynxMap with
                | [v] => pure v
                | _ => lynxMatchNext ())
            (fun _ =>
              match (generalizing := false) m with
              | v => do
                let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "phase"))
                match r with
                | .tuple ⟨[.atom "ok", x]⟩ => pure x
                | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                | x => .error (.error (.tuple #[.atom "case_clause", x])))
        let eq ← Result.ofExcept (Erlang.erlang.«==/2» ph (.atom "closed"))
        match eq with
        | .atom "false" => pure (.tuple #[.atom "noreply", st])
        | .atom "true" => do
          let s' ← Elixir.Cordial.Server.Syslog.«demonitor_consumer/1» (lawDispatch depth) st
          pure (.tuple #[.atom "stop", .atom "normal", s'])
        | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hgm := mapLookup_getMapKeys hs.h_mach
  have hgp := mapLookup_getMapKeys hs.valid_mach.h_phase
  simp only [hgm, hgp, pure, Result.ok_bind]
  rcases hs.valid_mach.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    exact .ok hs.toValid
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    refine (demonitor_consumer_yields hs.toValid).bind fun st' hst' => ?_
    exact .ok hst'
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    exact .ok hs.toValid

private theorem finish_setopts_ok_yields {depth : Nat} {self : PID} {st : Term} (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.CallReturn ValidState (syslogAllowed.receives self))
      (GenServer.CallReturn ValidState (syslogAllowed.receives self))
      (do
        let m ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
              (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              match (generalizing := false) st with
              | lynxMap =>
                match Term.getMapKeys [.atom "machine"] lynxMap with
                | [v] => pure v
                | _ => lynxMatchNext ())
            (fun _ =>
              match (generalizing := false) st with
              | v => do
                let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "machine"))
                match r with
                | .tuple ⟨[.atom "ok", x]⟩ => pure x
                | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                | x => .error (.error (.tuple #[.atom "case_clause", x])))
        let ph ←
          (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
              (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
            (fun lynxMatchNext =>
              match (generalizing := false) m with
              | lynxMap =>
                match Term.getMapKeys [.atom "phase"] lynxMap with
                | [v] => pure v
                | _ => lynxMatchNext ())
            (fun _ =>
              match (generalizing := false) m with
              | v => do
                let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "phase"))
                match r with
                | .tuple ⟨[.atom "ok", x]⟩ => pure x
                | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                | x => .error (.error (.tuple #[.atom "case_clause", x])))
        let eq ← Result.ofExcept (Erlang.erlang.«==/2» ph (.atom "closed"))
        match eq with
        | .atom "false" => pure (.tuple #[.atom "reply", .atom "ok", st])
        | .atom "true" => do
          let s' ← Elixir.Cordial.Server.Syslog.«demonitor_consumer/1» (lawDispatch depth) st
          pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", s'])
        | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hgm := mapLookup_getMapKeys hs.h_mach
  have hgp := mapLookup_getMapKeys hs.valid_mach.h_phase
  simp only [hgm, hgp, pure, Result.ok_bind]
  rcases hs.valid_mach.valid_phase with rfl | rfl | ⟨err, rfl⟩
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    exact .ok ⟨trivial, hs.toValid⟩
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    refine (demonitor_consumer_yields hs.toValid).bind fun st' hst' => ?_
    exact .ok ⟨trivial, hst'⟩
  · simp only [Erlang.erlang.«==/2», Result.ofExcept_ok, Result.ok_bind]
    exact .ok ⟨trivial, hs.toValid⟩

private theorem execute_actions_closed_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries active buf}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmCl : ValidMachineAt mEntries (.atom "closed") active (.atom "false") buf .nil) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth)
        (Term.list [.atom "notify_closed", .atom "close"]) (.map entries)) := by
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, h_struct, h_into, h_tag]
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon h_tag h_mach hmCl
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  dsimp only [Term.list]
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [hks3]
  refine (send_if_into_yields (lawDispatch depth) into (.tuple #[tag, .atom "closed"])).bind fun _ _ => ?_
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [hcs_eq, Result.ofExcept_ok, Result.ok_bind]
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  exact .ok ⟨.map e', rfl, hs'.toValid⟩

private theorem execute_actions_error_yields {depth : Nat} {self : PID} {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries active buf err}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmCl : ValidMachineAt mEntries (.atom "closed") active (.atom "false") buf .nil) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth)
        (Term.list [.tuple #[.atom "notify_error", err], .atom "close"]) (.map entries)) := by
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, h_struct, h_into, h_tag]
  obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_closed (depth := depth)
    h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon h_tag h_mach hmCl
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  dsimp only [Term.list]
  split
  · rename_i heq; simp at heq
  simp only [hks3]
  refine (send_if_into_yields (lawDispatch depth) into
    (.tuple #[tag, .tuple #[.atom "error", err]])).bind fun _ _ => ?_
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [hcs_eq, Result.ofExcept_ok, Result.ok_bind]
  unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
  exact .ok ⟨.map e', rfl, hs'.toValid⟩

private theorem execute_actions_closing_error_yields {depth : Nat} {self : PID}
    {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries active buf acts}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmCl : ValidMachineAt mEntries (.atom "closed") active (.atom "false") buf .nil)
    (hacts : ClosingErrorActions acts) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts (.map entries)) := by
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, h_struct, h_into, h_tag]
  induction hacts with
  | terminal err =>
    exact execute_actions_error_yields (depth := depth) (err := err)
      h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon
      h_tag h_mach hmCl
  | step ha _ ih =>
    cases ha with
    | deliver v =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .tuple #[.atom "syslog", v]])).bind fun _ _ => ih
    | passive =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .atom "passive"])).bind fun _ _ => ih

private theorem execute_actions_draining_close_yields {depth : Nat} {self : PID}
    {throwing : Term → Prop}
    {entries sock into intoMon tag mEntries err active buf q acts}
    (h_struct : Term.mapLookup entries (.atom "__struct__") = some (.atom "Elixir.Cordial.Server.Syslog"))
    (h_transport : Term.mapLookup entries (.atom "transport") = some (.atom "Elixir.Cordial.SyslogServerLawDirectTransport"))
    (h_sock : Term.mapLookup entries (.atom "socket") = some sock)
    (h_into : Term.mapLookup entries (.atom "into") = some into)
    (h_into_mon : Term.mapLookup entries (.atom "into_mon") = some intoMon)
    (h_opener : ∃ opener, Term.mapLookup entries (.atom "opener") = some opener)
    (h_opener_mon : ∃ openerMon, Term.mapLookup entries (.atom "opener_mon") = some openerMon)
    (h_tag : Term.mapLookup entries (.atom "tag") = some tag)
    (h_mach : Term.mapLookup entries (.atom "machine") = some (.map mEntries))
    (hmDr : ValidMachineAt mEntries (.tuple #[.atom "draining", err]) active (.atom "false") buf q)
    (hacts : DrainingCloseActions acts) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts (.map entries)) := by
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, h_struct, h_into, h_tag]
  induction hacts with
  | close =>
    obtain ⟨e', hcs_eq, hs'⟩ := close_socket_after_machine_non_open (depth := depth)
      h_struct h_transport h_sock h_into h_into_mon h_opener h_opener_mon
      h_tag h_mach hmDr (by simp)
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    split
    · rename_i heq; simp at heq
    split
    · rename_i heq; simp at heq
    split
    · rename_i heq; simp at heq
    simp only [hcs_eq, Result.ofExcept_ok, Result.ok_bind]
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    exact .ok ⟨.map e', rfl, hs'.toValid⟩
  | step ha _ ih =>
    cases ha with
    | deliver v =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .tuple #[.atom "syslog", v]])).bind fun _ _ => ih
    | passive =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .atom "passive"])).bind fun _ _ => ih

private theorem execute_actions_draining_error_yields {depth : Nat} {self : PID}
    {throwing : Term → Prop}
    {st acts : Term} (hs : ValidState st) (hacts : DrainingErrorActions acts) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, hs.h_struct, hs.h_into, hs.h_tag]
  induction hacts with
  | terminal err =>
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    split
    · rename_i heq; simp at heq
    simp only [hks3]
    refine (send_if_into_yields (lawDispatch depth) into
      (.tuple #[tag, .tuple #[.atom "error", err]])).bind fun _ _ => ?_
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    exact .ok ⟨.map entries, rfl, hs.toValid⟩
  | step ha _ ih =>
    cases ha with
    | deliver v =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .tuple #[.atom "syslog", v]])).bind fun _ _ => ih
    | passive =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .atom "passive"])).bind fun _ _ => ih

private theorem execute_actions_delivery_yields {depth : Nat} {self : PID}
    {throwing : Term → Prop}
    {st acts : Term} (hs : ValidState st) (hacts : DeliveryActions acts) :
    Result.Yields syslogAllowed self
      (fun res => ∃ st', res = .tuple #[.atom "ok", st'] ∧ ValidState st') throwing
      (Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hks3 : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "tag"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, tag] := by
    simp [Term.getMapKeys_map, hs.h_struct, hs.h_into, hs.h_tag]
  induction hacts with
  | nil =>
    unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
    exact .ok ⟨.map entries, rfl, hs.toValid⟩
  | cons ha _ ih =>
    cases ha with
    | deliver v =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .tuple #[.atom "syslog", v]])).bind fun _ _ => ih
    | passive =>
      unfold Elixir.Cordial.Server.Syslog.«execute_actions/2»
      simp only [hks3]
      exact (send_if_into_yields (lawDispatch depth) into
        (.tuple #[tag, .atom "passive"])).bind fun _ _ => ih

private theorem step_and_handle_closed_yields {depth : Nat} {self : PID} {st : Term}
    (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (Elixir.Cordial.Server.Syslog.«step_and_handle/2» (lawDispatch depth) st (.atom "closed")) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«step_and_handle/2»
  rcases step_closed_preserves hs.valid_mach with
    ⟨mCl, acts, hstep, hmCl, hacts⟩ | ⟨err, rfl, hstep⟩
  · have hupM := update_of_lookup (newV := .map mCl) hs.h_mach
    let sMid := Term.mapPut (.atom "machine") (.map mCl) entries
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    rcases hacts with ⟨rfl, rfl⟩ | rfl
    · have hsock : sock = .atom "nil" := hs.closed_nil_sock rfl
      subst hsock
      have hsMid : ValidStateAt sMid (.atom "nil") into intoMon tag mCl (.atom "closed") active (.atom "false") buf .nil := {
        h_struct := by simp [sMid, Term.mapLookup_mapPut, hs.h_struct]
        h_transport := by simp [sMid, Term.mapLookup_mapPut, hs.h_transport]
        h_sock := by simp [sMid, Term.mapLookup_mapPut, hs.h_sock]
        h_into := by simp [sMid, Term.mapLookup_mapPut, hs.h_into]
        h_into_mon := by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon]
        h_opener := by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩
        h_opener_mon := by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩
        h_tag := by simp [sMid, Term.mapLookup_mapPut, hs.h_tag]
        h_mach := mapLookup_put_same "machine" _ _
        valid_mach := hmCl
        closed_nil_sock := fun _ => rfl
        draining_nil_sock := fun _ _ => rfl
        nil_sock_unarmed := fun _ => rfl
        open_nil_sock_empty_queue := fun _ _ => rfl
      }
      simp only [Elixir.Cordial.Server.Syslog.«execute_actions/2», pure, Result.ok_bind]
      exact finish_step_ok_yields hsMid.toValid
    · refine (execute_actions_closed_yields (depth := depth)
        (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
        (mEntries := mCl) (active := active) (buf := buf)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
        (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
        (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
        (mapLookup_put_same "machine" _ _)
        hmCl).bind fun res hres => ?_
      rcases hres with ⟨st', rfl, hst'⟩
      exact finish_step_ok_yields hst'
  · have hsock : sock = .atom "nil" := hs.draining_nil_sock err rfl
    obtain ⟨harm, _, _, _, _⟩ := hs.valid_mach.draining_invariants err rfl
    subst hsock
    subst harm
    have hupM := update_of_lookup (newV := .map mEntries) hs.h_mach
    have hsMid := hs.update_machine_non_open_nil_sock hs.valid_mach (by simp)
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    simp only [Elixir.Cordial.Server.Syslog.«execute_actions/2», pure, Result.ok_bind]
    exact finish_step_ok_yields hsMid.toValid

private theorem step_and_handle_error_yields {depth : Nat} {self : PID} {st reason : Term}
    (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (Elixir.Cordial.Server.Syslog.«step_and_handle/2» (lawDispatch depth) st (.tuple #[.atom "error", reason])) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«step_and_handle/2»
  rcases step_error_preserves (reason := reason) hs.valid_mach with
    ⟨mCl, acts, hstep, hmCl, hacts⟩ | ⟨err, rfl, hstep⟩
  · have hupM := update_of_lookup (newV := .map mCl) hs.h_mach
    let sMid := Term.mapPut (.atom "machine") (.map mCl) entries
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    rcases hacts with ⟨rfl, rfl⟩ | ⟨err, rfl⟩
    · have hsock : sock = .atom "nil" := hs.closed_nil_sock rfl
      subst hsock
      have hsMid : ValidStateAt sMid (.atom "nil") into intoMon tag mCl (.atom "closed") active (.atom "false") buf .nil := {
        h_struct := by simp [sMid, Term.mapLookup_mapPut, hs.h_struct]
        h_transport := by simp [sMid, Term.mapLookup_mapPut, hs.h_transport]
        h_sock := by simp [sMid, Term.mapLookup_mapPut, hs.h_sock]
        h_into := by simp [sMid, Term.mapLookup_mapPut, hs.h_into]
        h_into_mon := by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon]
        h_opener := by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩
        h_opener_mon := by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩
        h_tag := by simp [sMid, Term.mapLookup_mapPut, hs.h_tag]
        h_mach := mapLookup_put_same "machine" _ _
        valid_mach := hmCl
        closed_nil_sock := fun _ => rfl
        draining_nil_sock := fun _ _ => rfl
        nil_sock_unarmed := fun _ => rfl
        open_nil_sock_empty_queue := fun _ _ => rfl
      }
      simp only [Elixir.Cordial.Server.Syslog.«execute_actions/2», pure, Result.ok_bind]
      exact finish_step_ok_yields hsMid.toValid
    · refine (execute_actions_error_yields (depth := depth) (err := err)
        (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
        (mEntries := mCl) (active := active) (buf := buf)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
        (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
        (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
        (mapLookup_put_same "machine" _ _)
        hmCl).bind fun res hres => ?_
      rcases hres with ⟨st', rfl, hst'⟩
      exact finish_step_ok_yields hst'
  · have hsock : sock = .atom "nil" := hs.draining_nil_sock err rfl
    obtain ⟨harm, _, _, _, _⟩ := hs.valid_mach.draining_invariants err rfl
    subst hsock
    subst harm
    have hupM := update_of_lookup (newV := .map mEntries) hs.h_mach
    have hsMid := hs.update_machine_non_open_nil_sock hs.valid_mach (by simp)
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    simp only [Elixir.Cordial.Server.Syslog.«execute_actions/2», pure, Result.ok_bind]
    exact finish_step_ok_yields hsMid.toValid

private theorem step_and_handle_data_yields {depth : Nat} {self : PID}
    {entries sock into intoMon tag mEntries phase active armed buf q}
    (hs : ValidStateAt entries sock into intoMon tag mEntries phase active armed buf q)
    (hnonil : sock ≠ .atom "nil")
    (cbs : List UInt8) :
    Result.Yields syslogAllowed self
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (Elixir.Cordial.Server.Syslog.«step_and_handle/2» (lawDispatch depth) (.map entries)
        (.tuple #[.atom "data", bin cbs])) := by
  have hkeys : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  unfold Elixir.Cordial.Server.Syslog.«step_and_handle/2»
  rcases step_data_preserves hs.valid_mach cbs with
    ⟨m', a', arm', buf', q', acts, hstep, hm', hvacts⟩ |
    ⟨mDr, err, aDr, bufDr, qDr, acts, hstep, hmDr, hacts⟩ |
    ⟨mCl, aCl, bufCl, acts, hstep, hmCl, hacts⟩
  · have hupM := update_of_lookup (newV := .map m') hs.h_mach
    have hs' := hs.update_machine_open hm' (fun h => absurd h hnonil) (fun h => absurd h hnonil)
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    refine (execute_open_actions_yields hvacts hs'.toValid).bind fun res hres => ?_
    rcases hres with ⟨st', rfl, hst'⟩ | ⟨_err, st', rfl, hst'⟩
    · exact finish_step_ok_yields hst'
    · exact .ok hst'
  · have hupM := update_of_lookup (newV := .map mDr) hs.h_mach
    let sMid := Term.mapPut (.atom "machine") (.map mDr) entries
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    rcases hacts with ⟨rfl, rfl⟩ | hvacts
    · exact absurd (hs.draining_nil_sock err rfl) hnonil
    · refine (execute_actions_draining_close_yields (depth := depth)
        (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
        (mEntries := mDr) (err := err) (active := aDr) (buf := bufDr) (q := qDr)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
        (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
        (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
        (mapLookup_put_same "machine" _ _)
        hmDr hvacts).bind fun res hres => ?_
      rcases hres with ⟨st', rfl, hst'⟩
      exact finish_step_ok_yields hst'
  · have hupM := update_of_lookup (newV := .map mCl) hs.h_mach
    let sMid := Term.mapPut (.atom "machine") (.map mCl) entries
    simp only [hkeys, hstep, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
      Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
    rcases hacts with ⟨rfl, rfl⟩ | hvacts
    · exact absurd (hs.closed_nil_sock rfl) hnonil
    · refine (execute_actions_closing_error_yields (depth := depth)
        (entries := sMid) (sock := sock) (into := into) (intoMon := intoMon) (tag := tag)
        (mEntries := mCl) (active := aCl) (buf := bufCl)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_struct])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_transport])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_sock])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into])
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_into_mon])
        (by rcases hs.h_opener with ⟨o, ho⟩; exact ⟨o, by simp [sMid, Term.mapLookup_mapPut, ho]⟩)
        (by rcases hs.h_opener_mon with ⟨om, hom⟩; exact ⟨om, by simp [sMid, Term.mapLookup_mapPut, hom]⟩)
        (by simp [sMid, Term.mapLookup_mapPut, hs.h_tag])
        (mapLookup_put_same "machine" _ _)
        hmCl hvacts).bind fun res hres => ?_
      rcases hres with ⟨st', rfl, hst'⟩
      exact finish_step_ok_yields hst'

-- ---------------------------------------------------------------------------
-- 7. `handle_call/3`, `handle_info/2`, `terminate/2`, and `init/1` proofs
-- ---------------------------------------------------------------------------

private theorem handle_call_yields (depth : Nat) {self : PID} (req caller st : Term) (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.CallReturn ValidState (syslogAllowed.receives self))
      (GenServer.CallReturn ValidState (syslogAllowed.receives self))
      (Elixir.Cordial.Server.Syslog.«handle_call/3» (lawDispatch depth) req caller st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hm := hs.valid_mach
  have hks_ms : Term.getMapKeys [.atom "__struct__", .atom "machine", .atom "socket"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries, sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, hs.h_sock, Option.bind_some, Option.getD_some]
  have hks_m : Term.getMapKeys [.atom "__struct__", .atom "machine"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", .map mEntries] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_mach, Option.bind_some, Option.getD_some]
  have hks_s : Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkm_p : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map mEntries) =
      [.atom "Elixir.Cordial.Machine.Syslog", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have reply_err1 : ∀ (a : String),
      Result.Yields syslogAllowed self
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (do
          let err ← Result.ofExcept (Elixir.Cordial.Error.«new/1» (.atom a))
          pure (.tuple #[.atom "reply", .tuple #[.atom "error", err], .map entries])) := by
    intro a
    unfold Elixir.Cordial.Error.«new/1» Elixir.Cordial.Error.«new/2»
    simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
    exact .ok ⟨trivial, hs.toValid⟩
  have reply_err2 : ∀ (a : String) (b : Term),
      Result.Yields syslogAllowed self
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (do
          let err ← Result.ofExcept (Elixir.Cordial.Error.«new/2» (.atom a) b)
          pure (.tuple #[.atom "reply", .tuple #[.atom "error", err], .map entries])) := by
    intro a b
    unfold Elixir.Cordial.Error.«new/2»
    simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
    exact .ok ⟨trivial, hs.toValid⟩
  have clause8 :
      Result.Yields syslogAllowed self
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (do
          let err ← Result.ofExcept (Elixir.Cordial.Error.«new/2» (.atom "invalid_request") req)
          pure (.tuple #[.atom "reply", .tuple #[.atom "error", err], .map entries])) :=
    reply_err2 "invalid_request" req
  have clause7 : ∀ opts,
      (phase = .atom "open" ∧ sock ≠ .atom "nil") ∨ (∃ err, phase = .tuple #[.atom "draining", err]) →
      Result.Yields syslogAllowed self
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (GenServer.CallReturn ValidState (syslogAllowed.receives self))
        (do
          let p ← Result.ofExcept (Elixir.Cordial.Server.Syslog.«parse_setopts/2» opts (.atom "none"))
          match p with
          | .tuple ⟨[.atom "ok", .atom "none"]⟩ => pure (.tuple #[.atom "reply", .atom "ok", .map entries])
          | .tuple ⟨[.atom "ok", .tuple ⟨[.atom "set", mode]⟩]⟩ => do
            let sa ← Result.ofExcept (Elixir.Cordial.Machine.Syslog.«set_active/2» (.map mEntries) mode)
            match sa with
            | .tuple ⟨[.atom "ok", next_m, acts]⟩ => do
              let next_s ←
                (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
                    (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
                  (fun lynxMatchNext =>
                    Lynx.Result.guard (Result.ofExcept (Erlang.erlang.«is_map/1» (.map entries)))
                      (fun _ => Result.ofExcept (Erlang.maps.«update/3» (.atom "machine") next_m (.map entries)))
                      lynxMatchNext)
                  (fun _ => .error (.error (.tuple #[.atom "badmap", .map entries])))
              let ex ← Elixir.Cordial.Server.Syslog.«execute_actions/2» (lawDispatch depth) acts next_s
              match ex with
              | .tuple ⟨[.atom "ok", final_s]⟩ =>
                do
                  let m ←
                    (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
                        (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
                      (fun lynxMatchNext =>
                        match (generalizing := false) final_s with
                        | lynxMap =>
                          match Term.getMapKeys [.atom "machine"] lynxMap with
                          | [v] => pure v
                          | _ => lynxMatchNext ())
                      (fun _ =>
                        match (generalizing := false) final_s with
                        | v => do
                          let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "machine"))
                          match r with
                          | .tuple ⟨[.atom "ok", x]⟩ => pure x
                          | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                          | x => .error (.error (.tuple #[.atom "case_clause", x])))
                  let ph ←
                    (fun {lynxValue : Type} (lynxBody : (Unit → Result lynxValue) → Result lynxValue)
                        (lynxNext : Unit → Result lynxValue) => lynxBody lynxNext)
                      (fun lynxMatchNext =>
                        match (generalizing := false) m with
                        | lynxMap =>
                          match Term.getMapKeys [.atom "phase"] lynxMap with
                          | [v] => pure v
                          | _ => lynxMatchNext ())
                      (fun _ =>
                        match (generalizing := false) m with
                        | v => do
                          let r ← Result.ofExcept (Erlang.elixir_erl_pass.«no_parens_remote/2» v (.atom "phase"))
                          match r with
                          | .tuple ⟨[.atom "ok", x]⟩ => pure x
                          | .tuple ⟨[.atom "error", x]⟩ => .error (.error x)
                          | x => .error (.error (.tuple #[.atom "case_clause", x])))
                  let eq ← Result.ofExcept (Erlang.erlang.«==/2» ph (.atom "closed"))
                  match eq with
                  | .atom "false" => pure (.tuple #[.atom "reply", .atom "ok", final_s])
                  | .atom "true" => do
                    let s' ← Elixir.Cordial.Server.Syslog.«demonitor_consumer/1» (lawDispatch depth) final_s
                    pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", s'])
                  | other => .error (.error (.tuple #[.atom "case_clause", other]))
              | .tuple ⟨[.atom "stop_error", err, closed_s]⟩ =>
                pure (.tuple #[.atom "stop", .atom "normal", .tuple #[.atom "error", err], closed_s])
              | other => .error (.error (.tuple #[.atom "case_clause", other]))
            | err@(.tuple ⟨[.atom "error", _]⟩) => pure (.tuple #[.atom "reply", err, .map entries])
            | other => .error (.error (.tuple #[.atom "case_clause", other]))
          | err@(.tuple ⟨[.atom "error", _]⟩) => pure (.tuple #[.atom "reply", err, .map entries])
          | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
    intro opts hphase
    rcases parse_setopts_total opts (.atom "none") with ⟨parsed, hparse, hcase⟩ | ⟨err, hparse⟩
    · simp only [hparse, Result.ofExcept_ok, Result.ok_bind]
      rcases hcase with rfl | ⟨mode, rfl⟩
      · exact .ok ⟨trivial, hs.toValid⟩
      · rcases hphase with ⟨rfl, hsnil⟩ | ⟨err, rfl⟩
        · rcases set_active_preserves (mode := mode) hm with
            ⟨m', a', arm', q', acts, hsa, hm', hvacts⟩ | ⟨err, hsa⟩
          · have hupM := update_of_lookup (newV := .map m') hs.h_mach
            have hs' := hs.update_machine_open hm' (fun h => absurd h hsnil) (fun h => absurd h hsnil)
            simp only [hsa, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
              Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
            refine (execute_open_actions_yields hvacts hs'.toValid).bind fun res hres => ?_
            rcases hres with ⟨st', rfl, hst'⟩ | ⟨err', st', rfl, hst'⟩
            · exact finish_setopts_ok_yields hst'
            · exact .ok ⟨trivial, hst'⟩
          · simp only [hsa, Result.ofExcept_ok, Result.ok_bind]
            exact .ok ⟨trivial, hs.toValid⟩
        · have hsock : sock = .atom "nil" := hs.draining_nil_sock err rfl
          subst hsock
          obtain ⟨harm, _, _, _, _⟩ := hm.draining_invariants err rfl
          subst harm
          rcases set_active_draining_preserves (mode := mode) hm with
            ⟨m', a', acts, hsa, hm', hvacts⟩ | ⟨m', a', q', acts, hsa, hm', hvacts⟩ | ⟨err', hsa⟩
          · have hupM := update_of_lookup (newV := .map m') hs.h_mach
            have hs' := hs.update_machine_non_open_nil_sock hm' (by simp)
            simp only [hsa, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
              Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
            refine (execute_actions_draining_error_yields hs'.toValid hvacts).bind fun res hres => ?_
            rcases hres with ⟨st', rfl, hst'⟩
            exact finish_setopts_ok_yields hst'
          · have hupM := update_of_lookup (newV := .map m') hs.h_mach
            have hs' := hs.update_machine_non_open_nil_sock hm' (by simp)
            simp only [hsa, Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
              Result.ofExcept_ok, Result.ok_bind, hupM, Term.true]
            refine (execute_actions_delivery_yields hs'.toValid hvacts).bind fun res hres => ?_
            rcases hres with ⟨st', rfl, hst'⟩
            exact finish_setopts_ok_yields hst'
          · simp only [hsa, Result.ofExcept_ok, Result.ok_bind]
            exact .ok ⟨trivial, hs.toValid⟩
    · simp only [hparse, Result.ofExcept_ok, Result.ok_bind]
      exact .ok ⟨trivial, hs.toValid⟩
  unfold Elixir.Cordial.Server.Syslog.«handle_call/3»
  dsimp only
  -- Clause 1: {:attach, nil}
  split
  · simp only [hks_ms]
    split
    · rename_i heq4
      simp only [List.cons.injEq, and_true, true_and] at heq4
      rcases heq4 with ⟨hm_eq4, _⟩
      rw [← hm_eq4]
      simp only [hkm_p]
      split
      · exact reply_err2 _ _
      · split
        · simp only [hks_ms]; split
          · rename_i heq5
            simp only [List.cons.injEq, and_true, true_and] at heq5
            rw [← heq5.1]
            simp only [hkm_p]; split
            · rename_i heqm
              rw [hks_m] at heqm
              simp only [List.cons.injEq, and_true, true_and] at heqm
              rw [← heqm, hkm_p]
              rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
              · simp only [hkm_p]; exact reply_err2 _ _
              · exact reply_err1 _
              · simp only [hkm_p]; exact reply_err2 _ _
            · exfalso; simp_all
          · simp only [hks_m, hkm_p]
            rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
            · exact reply_err2 _ _
            · exact reply_err1 _
            · exact reply_err2 _ _
        · simp only [hks_m, hkm_p]
          rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
          · exact reply_err2 _ _
          · exact reply_err1 _
          · exact reply_err2 _ _
    · split
      · simp only [hks_ms]; split
        · rename_i heqm
          rw [hks_m] at heqm
          simp only [List.cons.injEq, and_true, true_and] at heqm
          rw [← heqm, hkm_p]
          rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
          · simp only [hkm_p]; exact reply_err2 _ _
          · exact reply_err1 _
          · simp only [hkm_p]; exact reply_err2 _ _
        · exfalso; simp_all
      · simp only [hks_m, hkm_p]
        rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
        · exact reply_err2 _ _
        · exact reply_err1 _
        · exact reply_err2 _ _
  · -- Not {:attach, nil}: Clause 2 {:attach, newSock}, {cpid, _}
    split
    · rename_i newSock cpid _ _
      simp only [hks_ms]
      split
      · rename_i heq
        simp only [List.cons.injEq, and_true, true_and] at heq
        rcases heq with ⟨hm_eq, hsnil⟩
        rw [← hm_eq]
        simp only [hkm_p]
        split
        · rename_i heqp
          simp only [List.cons.injEq, and_true, true_and] at heqp
          subst hsnil; subst heqp
          have hnonil : newSock ≠ .atom "nil" := fun h => by subst h; simp_all
          have harm : armed = .atom "false" := hs.nil_sock_unarmed rfl
          have hq0 : q = .nil := hs.open_nil_sock_empty_queue rfl rfl
          subst harm; subst hq0
          refine (release_opener_yields hs).bind fun rres hrres => ?_
          rcases hrres with ⟨eC, rfl | rfl, hsC⟩
          · refine (ensure_consumer_monitored_yields (callerPid := cpid) hsC).bind fun bst hbst => ?_
            rcases hbst with ⟨eB, intoB, monB, rfl, hsB⟩
            refine (activate_socket_yields hsB hnonil).bind fun res hres => ?_
            rcases hres with ⟨st', rfl, hst'⟩ | ⟨err, st', rfl, hst'⟩
            · exact .ok ⟨trivial, hst'⟩
            · exact .ok ⟨trivial, hst'⟩
          · unfold Elixir.Cordial.Error.«new/1» Elixir.Cordial.Error.«new/2»
            have hupS := update_of_lookup (newV := newSock) hsC.h_sock
            simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind, hupS]
            refine (close_silently_yields (hsC.update_sock_open hnonil).toValid).bind fun st' hst' => ?_
            exact .ok ⟨trivial, hst'⟩
        · simp only [hks_m, hkm_p]
          rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
          · exact reply_err2 _ _
          · exact reply_err1 _
          · exact reply_err2 _ _
      · simp only [hks_m, hkm_p]
        rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
        · exact reply_err2 _ _
        · exact reply_err1 _
        · exact reply_err2 _ _
    · -- Clause 3/4/5 {:attach, _}
      split
      · simp only [hks_m, hkm_p]
        rcases hm.valid_phase with rfl | rfl | ⟨err, rfl⟩
        · exact reply_err2 _ _
        · exact reply_err1 _
        · exact reply_err2 _ _
      · -- Clause 4/5 {:attach, _} (already impossible since Clause 3 didn't match)
        split
        · exfalso; simp_all
        · split
          · exfalso; simp_all
          · -- Clause 6 {:setopts, _}, closed
            split
            · simp only [hks_m, hkm_p]
              split
              · exact reply_err1 _
              · rename_i hnotcl
                rcases hm.valid_phase with rfl | hcl | ⟨err, rfl⟩
                · -- phase = :open -> Clause 7 checks socket == nil
                  simp only [hks_ms]
                  split
                  · rename_i heq
                    simp only [List.cons.injEq, and_true, true_and] at heq
                    rcases heq with ⟨hm_eq, _⟩
                    rw [← hm_eq]
                    simp only [hkm_p]
                    exact reply_err2 _ _
                  · rename_i hsnil_not
                    have hsnil : sock ≠ .atom "nil" := fun h => by
                      apply hsnil_not (.map mEntries); simp [h]
                    exact clause7 _ (.inl ⟨rfl, hsnil⟩)
                · exfalso; apply hnotcl; simp [hcl]
                · -- phase = {:draining, err} -> skips Clause 7, runs Clause 8
                  simp only [hks_ms]
                  split
                  · rename_i heq
                    simp only [List.cons.injEq, and_true, true_and] at heq
                    rcases heq with ⟨hm_eq, _⟩
                    rw [← hm_eq]
                    simp only [hkm_p]
                    exact clause7 _ (.inr ⟨err, rfl⟩)
                  · exact clause7 _ (.inr ⟨err, rfl⟩)
            · -- Not {:setopts, _}
              split
              · exfalso; simp_all
              · split
                · exfalso; simp_all
                · exact clause8

private theorem guard_and3_yields {self : PID} {ret thr : Term → Prop}
    {a b c : Except Exception Term} {yes no : Unit → Result Term}
    (ha : a = .ok Term.true ∨ a = .ok Term.false)
    (hb : b = .ok Term.true ∨ b = .ok Term.false)
    (hc : c = .ok Term.true ∨ c = .ok Term.false)
    (hyes : Result.Yields syslogAllowed self ret thr (yes ()))
    (hno : Result.Yields syslogAllowed self ret thr (no ())) :
    Result.Yields syslogAllowed self ret thr
      (Lynx.Result.guard
        (do
          let g1 ← Result.ofExcept a
          let g2 ← Result.ofExcept b
          let g3 ← Result.ofExcept c
          let g23 ← Result.ofExcept (Erlang.erlang.«and/2» g2 g3)
          Result.ofExcept (Erlang.erlang.«and/2» g1 g23))
        yes no) := by
  have hgf : ∀ (x y : Unit → Result Term), Result.guard (.ok (.atom "false")) x y = y () :=
    fun _ _ => rfl
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · simp only [ha, hb, hc, Term.true, Result.ofExcept_ok, Result.ok_bind,
      Erlang.erlang.«and/2», Result.guard_eq, Result.tryWith_ok]
    exact hyes
  all_goals
    simp only [ha, hb, hc, Term.true, Term.false, Result.ofExcept_ok, Result.ok_bind]
    have hfalse : ∀ (x y z : Term),
        (x = .atom "false" ∨ y = .atom "false" ∨ z = .atom "false") →
        (x = .atom "true" ∨ x = .atom "false") →
        (y = .atom "true" ∨ y = .atom "false") →
        (z = .atom "true" ∨ z = .atom "false") →
        (do
          let g23 ← Result.ofExcept (Erlang.erlang.«and/2» y z)
          Result.ofExcept (Erlang.erlang.«and/2» x g23)) = .ok (.atom "false") := by
      rintro _ _ _ h (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> first | rfl | (simp at h)
    rw [hfalse _ _ _ (by simp) (by simp) (by simp) (by simp), hgf]
    exact hno

private theorem handle_info_yields (depth : Nat) {self : PID} (msg st : Term) (hs : ValidState st) :
    Result.Yields syslogAllowed self
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (GenServer.InfoReturn ValidState (syslogAllowed.receives self))
      (Elixir.Cordial.Server.Syslog.«handle_info/2» (lawDispatch depth) msg st) := by
  rcases hs with ⟨entries, sock, into, intoMon, tag, mEntries, phase, active, armed, buf, q, rfl, hs⟩
  have hm := hs.valid_mach
  rcases hs.h_opener with ⟨opener, hopener⟩
  rcases hs.h_opener_mon with ⟨openerMon, hopenerMon⟩
  have hks_im : Term.getMapKeys [.atom "__struct__", .atom "into", .atom "into_mon"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", into, intoMon] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_into, hs.h_into_mon, Option.bind_some, Option.getD_some]
  have hks_oms : Term.getMapKeys [.atom "__struct__", .atom "opener", .atom "opener_mon", .atom "socket"]
      (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", opener, openerMon, sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hopener, hopenerMon, hs.h_sock, Option.bind_some, Option.getD_some]
  have hkm_p : Term.getMapKeys [.atom "__struct__", .atom "phase"] (.map mEntries) =
      [.atom "Elixir.Cordial.Machine.Syslog", phase] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hm.h_struct, hm.h_phase, Option.bind_some, Option.getD_some]
  have hks_s : Term.getMapKeys [.atom "__struct__", .atom "socket"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", sock] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, Option.bind_some, Option.getD_some]
  have hks_st : Term.getMapKeys [.atom "__struct__", .atom "socket", .atom "transport"] (.map entries) =
      [.atom "Elixir.Cordial.Server.Syslog", sock, .atom "Elixir.Cordial.SyslogServerLawDirectTransport"] := by
    simp only [Term.getMapKeys_map, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def, hs.h_struct, hs.h_sock, hs.h_transport, Option.bind_some, Option.getD_some]
  have hdown_ignore : ∀ (m p r s : Term),
      Elixir.Cordial.SyslogServerLawDirectTransport.«handle_msg/2»
        (.tuple #[.atom "DOWN", m, .atom "process", p, r]) s = .ok (.atom "ignore") :=
    fun _ _ _ _ => rfl
  unfold Elixir.Cordial.Server.Syslog.«handle_info/2»
  dsimp only
  -- Clause 1: {:DOWN, mon_ref, :process, pid, _reason} with matching into & into_mon (and mon_ref != nil)
  split
  · rename_i mref pid _
    simp only [hks_im]
    refine guard_and3_yields (exact_eq_bool into pid) (exact_eq_bool intoMon mref) (neq_nil_bool mref) ?_ ?_
    · refine (close_on_consumer_down_yields hs).bind fun st' hst' => ?_
      exact .ok hst'
    · -- Clause 2: {:DOWN, mon_ref, :process, pid, _reason} with socket == nil & matching opener & opener_mon
      simp only [hks_oms]
      split
      · refine guard_and3_yields (exact_eq_bool _ pid) (exact_eq_bool _ mref) (neq_nil_bool mref) ?_ ?_
        · have hup1 := update_of_lookup (newV := .atom "nil") hopener
          have hup2 : Erlang.maps.«update/3» (.atom "opener_mon") (.atom "nil")
              (.map (Term.mapPut (.atom "opener") (.atom "nil") entries)) =
              .ok (.map (Term.mapPut (.atom "opener_mon") (.atom "nil")
                (Term.mapPut (.atom "opener") (.atom "nil") entries))) :=
            update_of_lookup (v := openerMon) (by simp [Term.mapLookup_mapPut, hopenerMon])
          simp only [Erlang.erlang.«is_map/1», Result.guard_eq, Result.tryWith_ok,
            Result.ofExcept_ok, Result.ok_bind, hup1, hup2, Term.true]
          refine (close_silently_yields hs.clear_opener.toValid).bind fun st' hst' => ?_
          exact .ok hst'
        · simp only [hks_s]
          split
          · exact .ok hs.toValid
          · simp only [hks_st]
            rw [apply_direct_handle_msg, hdown_ignore]
            simp only [Result.ofExcept_ok, Result.ok_bind]
            exact .ok hs.toValid
      · simp only [hks_s]
        split
        · exact .ok hs.toValid
        · simp only [hks_st]
          rw [apply_direct_handle_msg, hdown_ignore]
          simp only [Result.ofExcept_ok, Result.ok_bind]
          exact .ok hs.toValid
  · -- Any other message
    simp only [hks_s]
    split
    · exact .ok hs.toValid
    · simp only [hks_st]
      rw [apply_direct_handle_msg]
      unfold Elixir.Cordial.SyslogServerLawDirectTransport.«handle_msg/2»
      split
      · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
        split
        · rename_i bytes _ _; rcases bytes with ⟨⟨cbs⟩⟩
          exact step_and_handle_data_yields hs (by simp) cbs
        · have hnew : Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "expected_binary_data") =
              .ok (Term.map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                (.atom "__exception__", .atom "true"), (.atom "reason", .atom "invalid_frame"),
                (.atom "detail", .atom "expected_binary_data")]) := rfl
          simp only [hnew, Result.ofExcept_ok, Result.ok_bind]
          refine (close_with_error_yields hs.toValid).bind fun st' hst' => ?_
          exact .ok hst'
        · exfalso; simp_all
        · exfalso; simp_all
        · exfalso; simp_all
      · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
        exact step_and_handle_closed_yields hs.toValid
      · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
        split
        · exfalso; simp_all
        · exfalso; simp_all
        · exfalso; simp_all
        · exact step_and_handle_closed_yields hs.toValid
        · split
          · split
            · exact step_and_handle_closed_yields hs.toValid
            · split
              · split
                · refine (close_with_error_yields hs.toValid).bind fun st' hst' => ?_
                  exact .ok hst'
                · exact step_and_handle_error_yields hs.toValid
              · exact step_and_handle_error_yields hs.toValid
          · exfalso; simp_all
      · simp only [pure, Except.pure, Result.ofExcept_ok, Result.ok_bind]
        exact .ok hs.toValid

private theorem terminate_publishes (depth : Nat) {self : PID} (reason st : Term) :
    Result.Publishes syslogAllowed self none
      (Elixir.Cordial.Server.Syslog.«terminate/2» (lawDispatch depth) reason st) := by
  unfold Elixir.Cordial.Server.Syslog.«terminate/2»
  dsimp only
  split
  · rename_i into intoMon mach openerMon sock tag transport _
    split
    · rename_i phase _
      have hdem : Result.Publishes syslogAllowed self none
          (do
            let c ← Result.ofExcept (Erlang.erlang.«/=/2» intoMon (.atom "nil"))
            match c with
            | .atom "false" => pure (.atom "ok")
            | .atom "true" => Erlang.erlang.«demonitor/2» (lawDispatch depth) intoMon (Term.list [.atom "flush"])
            | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
        rcases neq_nil_bool intoMon with ht | hf
        · simp only [ht, Term.true, Result.ofExcept_ok, Result.ok_bind]
          exact (demonitor_yields (throwing := fun _ => True) (lawDispatch depth) intoMon).publishes
        · simp only [hf, Term.false, Result.ofExcept_ok, Result.ok_bind]
          exact .ok
      refine hdem.bind' fun _ => ?_
      have hdem_opener : Result.Publishes syslogAllowed self none
          (do
            let c ← Result.ofExcept (Erlang.erlang.«/=/2» openerMon (.atom "nil"))
            match c with
            | .atom "false" => pure (.atom "ok")
            | .atom "true" => Erlang.erlang.«demonitor/2» (lawDispatch depth) openerMon (Term.list [.atom "flush"])
            | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
        rcases neq_nil_bool openerMon with ht | hf
        · simp only [ht, Term.true, Result.ofExcept_ok, Result.ok_bind]
          exact (demonitor_yields (throwing := fun _ => True) (lawDispatch depth) openerMon).publishes
        · simp only [hf, Term.false, Result.ofExcept_ok, Result.ok_bind]
          exact .ok
      refine hdem_opener.bind' fun _ => ?_
      have hclose : Result.Publishes syslogAllowed self none
          (do
            let c ← Result.ofExcept (Erlang.erlang.«/=/2» sock (Term.atom "nil"))
            match c with
            | Term.atom "false" => pure (Term.atom "ok")
            | Term.atom "true" => do
              let r ← Result.ofExcept (Erlang.erlang.«apply/3» (lawDispatch depth) transport (Term.atom "close") (Term.list [sock]))
              match r with
              | Term.atom "ok" => pure (Term.atom "ok")
              | other => Result.error (Exception.error (Term.tuple #[Term.atom "badmatch", other]))
            | other => Result.error (Exception.error (Term.tuple #[Term.atom "case_clause", other]))) := by
        rcases neq_nil_bool sock with hst | hsf
        · simp only [hst, Term.true, Result.ofExcept_ok, Result.ok_bind]
          cases hcl : (Erlang.erlang.«apply/3» (lawDispatch depth) transport (.atom "close") (Term.list [sock]) : Except Exception Term) with
          | error _ => exact .error
          | ok res =>
            simp only [Result.ofExcept_ok, Result.ok_bind]
            split
            · exact .ok
            · exact .error
        · simp only [hsf, Term.false, Result.ofExcept_ok, Result.ok_bind]
          exact .ok
      refine hclose.bind' fun _ => ?_
      refine Result.Publishes.bind' ?_ fun cond => ?_
      · unfold Result.andAlso
        refine Result.Publishes.bind ?_ fun b => ?_
        · split
          · exact Result.Publishes.ofExcept _
          · exact .ok
          · exact .ok
        · split
          · exact Result.Publishes.ofExcept _
          · exact .ok
          · exact .error
      · refine Result.Publishes.bind' ?_ fun _ => .ok
        simp only [Result.guard_eq, Result.tryWith_ok]
        split
        · exact .ok
        · exact (GenServer.send_yields (throwing := fun _ => True) (lawDispatch depth) into
            (.tuple #[tag, .atom "closed"]) fun t => msg_allowed t _).publishes
    · exact .error
  · exact .error

/-- `Server.Syslog.init/1` on `@direct_syslog_opts` yields `ValidState`. -/
theorem syslog_init (depth : Nat) :
    Result.Yields syslogAllowed [1]
      (GenServer.InitReturn ValidState (syslogAllowed.receives [1]))
      (GenServer.InitReturn ValidState (syslogAllowed.receives [1]))
      (Elixir.Cordial.Server.Syslog.«init/1» (lawDispatch depth)
        (Term.list
          [Term.tuple #[Term.atom "transport",
              Term.atom "Elixir.Cordial.SyslogServerLawDirectTransport"],
            Term.tuple #[Term.atom "tag", Term.atom "log"],
            Term.tuple #[Term.atom "active", Term.atom "once"],
            Term.tuple #[Term.atom "max_frame_size", Term.integer 8]])) := by
  let initBufEntries : List (Term × Term) :=
    [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Wire.Buffer"),
      (Term.atom "format", Term.atom "null"),
      (Term.atom "data", bin []),
      (Term.atom "max_frame_size", Term.integer 8)]
  let initMachEntries : List (Term × Term) :=
    [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Machine.Syslog"),
      (Term.atom "phase", Term.atom "open"),
      (Term.atom "active", Term.atom "once"),
      (Term.atom "socket_armed?", Term.atom "false"),
      (Term.atom "buffer", Term.map initBufEntries),
      (Term.atom "queue", Term.nil)]
  let initStateEntries : List (Term × Term) :=
    [(Term.atom "__struct__", Term.atom "Elixir.Cordial.Server.Syslog"),
      (Term.atom "transport", Term.atom "Elixir.Cordial.SyslogServerLawDirectTransport"),
      (Term.atom "socket", Term.atom "nil"),
      (Term.atom "into", Term.atom "nil"),
      (Term.atom "into_mon", Term.atom "nil"),
      (Term.atom "opener", Term.atom "nil"),
      (Term.atom "opener_mon", Term.atom "nil"),
      (Term.atom "tag", Term.atom "log"),
      (Term.atom "machine", Term.map initMachEntries)]
  have hinit :
      Elixir.Cordial.Server.Syslog.«init/1» (lawDispatch depth)
        (Term.list
          [Term.tuple #[Term.atom "transport",
              Term.atom "Elixir.Cordial.SyslogServerLawDirectTransport"],
            Term.tuple #[Term.atom "tag", Term.atom "log"],
            Term.tuple #[Term.atom "active", Term.atom "once"],
            Term.tuple #[Term.atom "max_frame_size", Term.integer 8]]) =
      .request (.trapExit true) (fun _ => .ok (.tuple #[.atom "ok", .map initStateEntries])) := by
    cases depth <;> rfl
  rw [hinit]
  refine .request (fun _ states => by cases states)
    (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => ?_
  refine .ok (ValidStateAt.toValid {
    h_struct := rfl
    h_transport := rfl
    h_sock := rfl
    h_into := rfl
    h_into_mon := rfl
    h_opener := ⟨.atom "nil", rfl⟩
    h_opener_mon := ⟨.atom "nil", rfl⟩
    h_tag := rfl
    h_mach := rfl
    valid_mach := {
      h_struct := rfl
      h_phase := rfl
      h_active := rfl
      h_armed := rfl
      h_buf := rfl
      h_q := rfl
      valid_phase := .inl rfl
      valid_active := trivial
      valid_armed := .inr rfl
      valid_buf := ⟨initBufEntries, [], 8, rfl, rfl, rfl, rfl, rfl⟩
      valid_q := trivial
      closed_invariants := fun h => by simp at h
      draining_invariants := fun _ h => by simp at h
      armed_invariants := fun h => by simp at h
    }
    closed_nil_sock := fun h => by simp at h
    draining_nil_sock := fun _ h => by simp at h
    nil_sock_unarmed := fun _ => rfl
    open_nil_sock_empty_queue := fun _ _ => rfl
  })

/-- `Server.Syslog`'s callbacks keep `ValidState` and satisfy `syslogAllowed`. -/
theorem syslog_keeps (depth : Nat) :
    GenServer.Keeps syslogAllowed [1]
      { «init/1» := some fun arg => Elixir.Cordial.Server.Syslog.«init/1» (lawDispatch depth) arg,
        «handle_call/3» := some fun req caller st =>
          Elixir.Cordial.Server.Syslog.«handle_call/3» (lawDispatch depth) req caller st,
        «handle_info/2» := some fun msg st =>
          Elixir.Cordial.Server.Syslog.«handle_info/2» (lawDispatch depth) msg st,
        «terminate/2» := some fun reason st =>
          Elixir.Cordial.Server.Syslog.«terminate/2» (lawDispatch depth) reason st }
      ValidState where
  allowed _ hs := serversOk_self (index := 0) rfl hs
  replies := serversAllowed_replies (index := 0) rfl
  call _ found req caller st hs _ := by
    cases found
    exact handle_call_yields depth req caller st hs
  info _ found msg st hs _ := by
    cases found
    exact handle_info_yields depth msg st hs
  terminate _ found reason st := by
    cases found
    exact terminate_publishes depth reason st

private theorem call_server_publishes {self : PID} (d : Dispatcher) (server req timeout : Term) :
    Result.Publishes syslogAllowed self none
      (Elixir.Cordial.Server.Syslog.«call_server/3» d server req timeout) := by
  unfold Elixir.Cordial.Server.Syslog.«call_server/3»
  refine (Result.Yields.tryWith (returns := fun _ => True) (returns' := fun _ => True)
    (throwing := fun _ => True) (throwing' := fun _ => True) ?_ (fun _ _ => .ok trivial) (fun ex _ => ?_)).publishes
  · apply Result.Yields.of_publishes
    exact GenServer.elixirCall_publishes d server req timeout fun _ _ _ _ => msg_allowed _ _
  · apply Result.Yields.of_publishes
    dsimp only
    split
    · exact Result.Publishes.bind' (Result.Publishes.ofExcept _) fun _ => .ok
    · exact Result.Publishes.bind' (Result.Publishes.ofExcept _) fun _ => .ok
    · exact Result.Publishes.bind' (Result.Publishes.ofExcept _) fun _ => .ok
    · exact Result.Publishes.bind' (Result.Publishes.ofExcept _) fun _ => .ok
    · exact Result.Publishes.bind' (Result.Publishes.ofExcept _) fun _ => .ok
    · exact .error

/-- `SyslogServerUnboundedClient.turn/1` publishes only messages allowed by `syslogAllowed`. -/
theorem client_turn_publishes {self : PID} (d : Dispatcher) (state : Term) :
    Result.Publishes syslogAllowed self none
      (Elixir.Cordial.SyslogServerUnboundedClient.«turn/1» d state) := by
  unfold Elixir.Cordial.SyslogServerUnboundedClient.«turn/1»
  unfold Elixir.Lynx.Client.«__choices__/1» Client.choices Client.choose
  dsimp only [Elixir.Cordial.SyslogServerUnboundedClient.lynx_literal_pxn4p2rk, Term.list]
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
      unfold Elixir.Cordial.Server.Syslog.«attach/3»
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 1: active_once
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 2: active_two
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 3: active_zero
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 4: active_false
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 5: active_true
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 6: invalid_opt
      unfold Elixir.Cordial.Server.Syslog.«setopts/3»
      simp only [Erlang.erlang.«is_list/1», Result.ofExcept, Lynx.Result.guard, Result.tryWith, Term.true]
      exact (call_server_publishes d _ _ _).bind' fun _ => .ok
    · -- 7: chunk_single
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 8: chunk_multi
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 9: chunk_partial
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 10: chunk_oversized
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 11: chunk_prefix_oversized
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 12: peer_closed
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 13: peer_error
      exact (GenServer.send_yields (throwing := fun _ => True) d _ _ fun t => msg_allowed t _).publishes.bind' fun _ => .ok
    · -- 14: crash
      exact .ok
    · -- default
      exact .error

end SyslogServerUnboundedProofs
