module

public import Lynx
public import Elixir.Cordial.Wire.MuxFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace Swap16Proofs

theorem swap16_bounds (p : Lynx.Term)
    (requires : Elixir.Cordial.WireLawsTest.«swap16_bounds:requires/1» p = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«swap16_bounds:ensures/1» p = .ok Lynx.Term.true := by
  cases p <;> simp [Elixir.Cordial.WireLawsTest.«swap16_bounds:requires/1»] at requires
  rename_i n
  obtain ⟨hge, hle⟩ := requires
  simp [Elixir.Cordial.WireLawsTest.«swap16_bounds:ensures/1»,
    Elixir.Cordial.Wire.MuxFrame.«swap16/1», hge, hle]
  omega

theorem swap16_involution (p : Lynx.Term)
    (requires : Elixir.Cordial.WireLawsTest.«swap16_involution:requires/1» p = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«swap16_involution:ensures/1» p = .ok Lynx.Term.true := by
  cases p <;> simp [Elixir.Cordial.WireLawsTest.«swap16_involution:requires/1»] at requires
  rename_i n
  obtain ⟨hge, hle⟩ := requires
  have h1 : 0 ≤ n / 256 + n % 256 * 256 := by omega
  have h2 : n / 256 + n % 256 * 256 ≤ 65535 := by omega
  simp [Elixir.Cordial.WireLawsTest.«swap16_involution:ensures/1»,
    Elixir.Cordial.Wire.MuxFrame.«swap16/1», hge, hle, h1, h2]
  have hdiv : (n / 256 + n % 256 * 256) / 256 = n % 256 := by omega
  rw [hdiv]
  omega

end Swap16Proofs
