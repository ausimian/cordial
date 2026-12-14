module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.MuxFrame
public import Elixir.Cordial.Machine.Connect
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace ConnectProofs

theorem connect_succeeds_on_zero (from_ dev_id port tag : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«connect_succeeds_on_zero:requires/4»
        from_ dev_id port tag = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«connect_succeeds_on_zero:ensures/4»
      from_ dev_id port tag = .ok Lynx.Term.true := by
  cases dev_id <;>
    simp [Elixir.Cordial.MachineLawsTest.«connect_succeeds_on_zero:requires/4», and_assoc] at requires
  cases port <;> simp at requires
  cases tag <;> simp at requires
  rcases requires with ⟨hd, hp1, hp2, ht⟩
  simp [Elixir.Cordial.MachineLawsTest.«connect_succeeds_on_zero:ensures/4»,
    Elixir.Cordial.Machine.Connect.«new/0»,
    Elixir.Cordial.Machine.Connect.«start/5»,
    Elixir.Cordial.Machine.Connect.«step/2»,
    Elixir.Cordial.Wire.MuxFrame.«swap16/1»,
    Erlang.maps.«update/3»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.binary_compareExact_eq,
    hd, hp1, hp2, ht]

theorem connect_closes_on_nonzero (from_ dev_id port tag code : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«connect_closes_on_nonzero:requires/5»
        from_ dev_id port tag code = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«connect_closes_on_nonzero:ensures/5»
      from_ dev_id port tag code = .ok Lynx.Term.true := by
  cases dev_id <;>
    simp [Elixir.Cordial.MachineLawsTest.«connect_closes_on_nonzero:requires/5», and_assoc] at requires
  cases port <;> simp at requires
  cases tag <;> simp at requires
  cases code <;> simp at requires
  rename_i d p t c
  rcases requires with ⟨hd, hp1, hp2, ht, hcode⟩
  have hne : c ≠ 0 := hcode
  have hstep :
      Elixir.Cordial.Machine.Connect.«step/2»
        (Lynx.Term.map
          [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Cordial.Machine.Connect"),
            (Lynx.Term.atom "pending", from_),
            (Lynx.Term.atom "phase", Lynx.Term.atom "connecting"),
            (Lynx.Term.atom "tag", Lynx.Term.integer t)])
        (Lynx.Term.tuple
          #[Lynx.Term.atom "frame",
            Lynx.Term.map
              [(Lynx.Term.atom "tag", Lynx.Term.integer t),
                (Lynx.Term.atom "payload",
                  Lynx.Term.map
                    [(Lynx.Term.bitstring ⟨#[77, 101, 115, 115, 97, 103, 101, 84, 121, 112, 101]⟩ 0
                        (Lynx.Term.Bitstring.valid_aligned _),
                      Lynx.Term.bitstring ⟨#[82, 101, 115, 117, 108, 116]⟩ 0
                        (Lynx.Term.Bitstring.valid_aligned _)),
                      (Lynx.Term.bitstring ⟨#[78, 117, 109, 98, 101, 114]⟩ 0
                        (Lynx.Term.Bitstring.valid_aligned _),
                      Lynx.Term.integer c)])]]) =
      (do
        let reason ← Elixir.Cordial.Wire.MuxFrame.«result_reason/1» (Lynx.Term.integer c)
        let err ← Elixir.Cordial.Error.«new/2» (Lynx.Term.atom "usbmux_error") reason
        pure (Lynx.Term.tuple
          #[Lynx.Term.map
              [(Lynx.Term.atom "__struct__", Lynx.Term.atom "Elixir.Cordial.Machine.Connect"),
                (Lynx.Term.atom "pending", Lynx.Term.atom "nil"),
                (Lynx.Term.atom "phase", Lynx.Term.atom "closed"),
                (Lynx.Term.atom "tag", Lynx.Term.integer t)],
            Lynx.Term.list
              [Lynx.Term.tuple #[Lynx.Term.atom "reply", from_, Lynx.Term.tuple #[Lynx.Term.atom "error", err]],
                Lynx.Term.atom "close"]])) := by
    simp [Elixir.Cordial.Machine.Connect.«step/2»,
      Erlang.maps.«update/3», Erlang.erlang.«/=/2», Erlang.erlang.«and/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.binary_compareExact_eq, hne]
  have hrr : ∃ r, Elixir.Cordial.Wire.MuxFrame.«result_reason/1» (Lynx.Term.integer c) = Except.ok r := by
    by_cases h1 : c = 1
    · subst h1; exact ⟨_, rfl⟩
    · by_cases h2 : c = 2
      · subst h2; exact ⟨_, rfl⟩
      · by_cases h3 : c = 3
        · subst h3; exact ⟨_, rfl⟩
        · by_cases h5 : c = 5
          · subst h5; exact ⟨_, rfl⟩
          · exact ⟨Lynx.Term.tuple #[Lynx.Term.atom "code", Lynx.Term.integer c],
              by simp [Elixir.Cordial.Wire.MuxFrame.«result_reason/1»]⟩
  obtain ⟨r, hr⟩ := hrr
  simp [Elixir.Cordial.MachineLawsTest.«connect_closes_on_nonzero:ensures/5»,
    Elixir.Cordial.Machine.Connect.«new/0»,
    Elixir.Cordial.Machine.Connect.«start/5»,
    Elixir.Cordial.Wire.MuxFrame.«swap16/1»,
    Erlang.maps.«update/3»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut,
    hd, hp1, hp2, ht, hstep, hr, Elixir.Cordial.Error.«new/2»]

end ConnectProofs
