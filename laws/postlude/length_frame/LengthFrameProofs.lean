module

public import Lynx
public import Elixir.Cordial.Wire.LengthFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace LengthFrameProofs

theorem length_frame_roundtrip (payload : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«length_frame_roundtrip:requires/1» payload = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«length_frame_roundtrip:ensures/1» payload = .ok Lynx.Term.true := by
  cases payload <;>
    simp [Elixir.Cordial.WireLawsTest.«length_frame_roundtrip:requires/1»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»] at requires
  rename_i bytes trailing valid
  rcases requires with ⟨hbin, hlen⟩
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    change
      Elixir.Cordial.WireLawsTest.«length_frame_roundtrip:ensures/1»
        (Lynx.Term.bitstring bytes 0 valid) = Except.ok Lynx.Term.true
    have hnot_big1 : ¬ (16777216 : Int) < bytes.size := by omega
    have hnot_big2 : ¬ (4294967295 : Int) < bytes.size := by omega
    have hnot_lt4 : ¬ (4 + (bytes.size : Int)) < 4 := by omega
    have hnot_lt_sz : ¬ (bytes.size : Int) < bytes.size := by omega
    let head := Lynx.Term.Bitstring.integerBits (bytes.size : Int) 32 Bool.false
    let tail := Lynx.Term.Bitstring.toBits bytes 0
    have hhead_len : head.length = 32 := by simp [head]
    have htail_len : tail.length = bytes.size * 8 :=
      Lynx.Term.Bitstring.toBits_length_aligned bytes
    have hmod : bytes.size % 2 ^ 32 = bytes.size := Nat.mod_eq_of_lt (by omega)
    have hdec : Lynx.Term.Bitstring.decodeInteger head Bool.false = bytes.size := by
      rw [Lynx.Term.Bitstring.decodeInteger_integerBits, hmod]
    have hof : Lynx.Term.Bitstring.ofBits tail = Lynx.Term.bitstring bytes 0 valid :=
      Lynx.Term.Bitstring.ofBits_toBits_aligned bytes
    have happ : Lynx.Term.Bitstring.append (Lynx.Term.Bitstring.ofBits head)
        (Lynx.Term.bitstring bytes 0 valid) =
        Except.ok (Lynx.Term.Bitstring.ofBits (head ++ tail)) := by
      rw [← hof]
      exact Lynx.Term.Bitstring.append_bits head tail
    have hmi : Lynx.Term.Bitstring.matchInteger
        (Lynx.Term.Bitstring.ofBits (head ++ tail)) (Lynx.Term.integer 32) 1 Bool.false Bool.false =
        some (Lynx.Term.integer bytes.size, Lynx.Term.bitstring bytes 0 valid) := by
      have h := Lynx.Term.Bitstring.matchInteger_prefix head tail
      rw [hhead_len, hdec, hof] at h
      exact h
    have hbin_size : (Lynx.Term.Bitstring.pack (head ++ tail)).size = 4 + bytes.size := by
      rw [Lynx.Term.Bitstring.pack_size, List.length_append, hhead_len, htail_len]
      omega
    have hlen_mod : (head ++ tail).length % 8 = 0 := by
      rw [List.length_append, hhead_len, htail_len]
      omega
    have hof_eq : Lynx.Term.Bitstring.ofBits (head ++ tail) =
        Lynx.Term.bitstring (Lynx.Term.Bitstring.pack (head ++ tail)) 0
          (Lynx.Term.Bitstring.valid_aligned _) := by
      unfold Lynx.Term.Bitstring.ofBits
      have hfin : (⟨(head ++ tail).length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 :=
        Fin.ext hlen_mod
      congr 1
    have his_bin_of :
        Erlang.erlang.«is_binary/1» (Lynx.Term.Bitstring.ofBits (head ++ tail)) =
        Except.ok Lynx.Term.true := by
      rw [hof_eq]
      rfl
    have hbyte_size_of :
        Erlang.erlang.«byte_size/1» (Lynx.Term.Bitstring.ofBits (head ++ tail)) =
        Except.ok (Lynx.Term.integer (4 + bytes.size : Nat)) := by
      rw [hof_eq]
      simp [Erlang.erlang.«byte_size/1», hbin_size]
    have hbit_div : Lynx.Term.Bitstring.bitSize bytes 0 % 8 = 0 := by
      simp only [Lynx.Term.Bitstring.bitSize]
      by_cases h : bytes = ByteArray.empty
      · simp [h]
      · simp [h]
    have henc : Elixir.Cordial.Wire.LengthFrame.«encode_raw/1» (Lynx.Term.bitstring bytes 0 valid) =
        Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.Bitstring.ofBits (head ++ tail)]) := by
      simp [Elixir.Cordial.Wire.LengthFrame.«encode_raw/1»,
        Elixir.Cordial.Wire.LengthFrame.«encode_raw/2»,
        Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
        Lynx.Term.Bitstring.integerSegment, Lynx.Term.Bitstring.binarySegment,
        hnot_big1, hnot_big2, hbit_div, Except.bind]
      change (do
        let _10 ← Lynx.Term.Bitstring.append (Lynx.Term.Bitstring.ofBits head)
          (Lynx.Term.bitstring bytes 0 valid)
        Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", _10])) = _
      rw [happ]
      rfl
    have hmb : Lynx.Term.Bitstring.matchBinary
        (Lynx.Term.bitstring bytes 0 valid) (Lynx.Term.integer bytes.size) 8 =
        some (Lynx.Term.bitstring bytes 0 valid,
          Lynx.Term.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned ⟨#[]⟩)) := by
      rw [Lynx.Term.Bitstring.matchBinary_eq_bitwise]
      have htake : tail.take (bytes.size * 8) = tail := List.take_of_length_le (by omega)
      have hdrop : tail.drop (bytes.size * 8) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [tail, htail_len, Nat.le_refl, true_and, Int.natCast_nonneg, Int.toNat_natCast,
        Nat.reduceLeDiff, ↓reduceIte, htake, hdrop]
      rw [hof]
      rfl
    have hdec_raw :
        Elixir.Cordial.Wire.LengthFrame.«decode_raw/1» (Lynx.Term.Bitstring.ofBits (head ++ tail)) =
        Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.bitstring bytes 0 valid]) := by
      simp only [Elixir.Cordial.Wire.LengthFrame.«decode_raw/1»,
        Elixir.Cordial.Wire.LengthFrame.«decode_raw/2»,
        Elixir.Cordial.Wire.LengthFrame.«take_raw/2»,
        his_bin_of, hbyte_size_of, hmi, hmb,
        Lynx.Term.Bitstring.extract, Lynx.Term.Bitstring.matchTail]
      simp [hnot_lt4, hnot_big1, hnot_lt_sz, hbit_div, Erlang.erlang.«byte_size/1»]
      rfl
    simp [Elixir.Cordial.WireLawsTest.«length_frame_roundtrip:ensures/1», henc, hdec_raw]
  | succ _ =>
    simp at hbin

end LengthFrameProofs
