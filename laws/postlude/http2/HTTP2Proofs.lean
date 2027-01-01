module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.HTTP2
public import Elixir.Cordial.HTTP2XPCLawsTest

@[expose] public section

namespace HTTP2Proofs

open Lynx.Term.Bitstring

@[simp] private theorem is_binary_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«is_binary/1» (.bitstring b 0 v) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«byte_size/1» (.bitstring b 0 v) = .ok (.integer b.size) := rfl

private theorem ofBitsAligned (bits : List Bool) (hmod : bits.length % 8 = 0) :
    ofBits bits = .bitstring (pack bits) 0 (valid_aligned _) := by
  unfold ofBits
  have hfin : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext hmod
  congr 1

private theorem is_binary_ofBits (bits : List Bool) (hmod : bits.length % 8 = 0) :
    Erlang.erlang.«is_binary/1» (ofBits bits) = .ok Lynx.Term.true := by
  rw [ofBitsAligned bits hmod]
  rfl

private theorem byte_size_ofBits (bits : List Bool) (hmod : bits.length % 8 = 0) :
    Erlang.erlang.«byte_size/1» (ofBits bits) = .ok (.integer (bits.length / 8 : Nat)) := by
  rw [ofBitsAligned bits hmod]
  simp only [Erlang.erlang.«byte_size/1», pack_size]
  have hdiv : (bits.length + 7) / 8 = bits.length / 8 := by omega
  rw [hdiv]

private theorem matchTail_aligned_ba (bytes : ByteArray) :
    matchTail (.bitstring bytes 0 (valid_aligned _)) (.atom "all") 8 = Bool.true := by
  simp only [matchTail, bitSize]
  by_cases h : bytes.size = 0 <;> simp [h]

private theorem matchBinary_all_ba (bytes : ByteArray) :
    matchBinary (.bitstring bytes 0 (valid_aligned _)) (.integer bytes.size) 8 =
      some (.bitstring bytes 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
  rcases bytes with ⟨⟨bs⟩⟩
  have hsz : bs.length * 8 ≤ bitSize ⟨bs.toArray⟩ 0 := by
    simp only [bitSize, ByteArray.size, List.size_toArray]
    by_cases h : bs.length = 0 <;> simp [h]
  simp [matchBinary, ByteArray.size, hsz, show bs.length * 8 / 8 = bs.length by omega]

private def hdrBits (len tc fl sid : Int) : List Bool :=
  integerBits len 24 Bool.false ++
    (integerBits tc 8 Bool.false ++
      (integerBits fl 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ integerBits sid 31 Bool.false)))

private theorem hdrBits_length (len tc fl sid : Int) :
    (hdrBits len tc fl sid).length = 72 := by
  simp [hdrBits]

private theorem build_frame_bits (len tc fl sid : Int) (payload : ByteArray) :
    Except.bind (integerSegment (.integer len) (.integer 24) 1 Bool.false) (fun s0 =>
      Except.bind (Except.bind (integerSegment (.integer tc) (.integer 8) 1 Bool.false) (fun s1 =>
        Except.bind (Except.bind (integerSegment (.integer fl) (.integer 8) 1 Bool.false) (fun s2 =>
          Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
            Except.bind (Except.bind (integerSegment (.integer sid) (.integer 31) 1 Bool.false) (fun s4 =>
              Except.bind (binarySegment (.bitstring payload 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                append s4 t)))
              (fun t => append s3 t)))
            (fun t => append s2 t)))
          (fun t => append s1 t)))
        (fun t => append s0 t)) =
      .ok (ofBits (hdrBits len tc fl sid ++ toBits payload 0)) := by
  have hof : ofBits (toBits payload 0) = .bitstring payload 0 (valid_aligned _) :=
    ofBits_toBits_aligned payload
  simp only [integerSegment, binarySegment_aligned, Except.bind, hdrBits]
  rw [← hof]
  simp [append_bits, List.append_assoc]

private theorem match_frame_header (len tc fl sid : Int) (payload : ByteArray)
    (hlen0 : 0 ≤ len) (hlen : len < 2 ^ 24)
    (htc0 : 0 ≤ tc) (htc : tc < 256)
    (hfl0 : 0 ≤ fl) (hfl : fl < 256)
    (hsid0 : 0 ≤ sid) (hsid : sid < 2 ^ 31) :
    let wire := ofBits (hdrBits len tc fl sid ++ toBits payload 0)
    let r1 := ofBits (integerBits tc 8 Bool.false ++
        (integerBits fl 8 Bool.false ++
          (integerBits 0 1 Bool.false ++ (integerBits sid 31 Bool.false ++ toBits payload 0))))
    let r2 := ofBits (integerBits fl 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ (integerBits sid 31 Bool.false ++ toBits payload 0)))
    let r3 := ofBits (integerBits 0 1 Bool.false ++
        (integerBits sid 31 Bool.false ++ toBits payload 0))
    let r4 := ofBits (integerBits sid 31 Bool.false ++ toBits payload 0)
    matchInteger wire (.integer 24) 1 Bool.false Bool.false = some (.integer len, r1) ∧
    matchInteger r1 (.integer 8) 1 Bool.false Bool.false = some (.integer tc, r2) ∧
    matchInteger r2 (.integer 8) 1 Bool.false Bool.false = some (.integer fl, r3) ∧
    matchInteger r3 (.integer 1) 1 Bool.false Bool.false = some (.integer 0, r4) ∧
    matchInteger r4 (.integer 31) 1 Bool.false Bool.false =
      some (.integer sid, .bitstring payload 0 (valid_aligned _)) := by
  obtain ⟨lenN, rfl⟩ := Int.eq_ofNat_of_zero_le hlen0
  obtain ⟨tcN, rfl⟩ := Int.eq_ofNat_of_zero_le htc0
  obtain ⟨flN, rfl⟩ := Int.eq_ofNat_of_zero_le hfl0
  obtain ⟨sidN, rfl⟩ := Int.eq_ofNat_of_zero_le hsid0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := matchInteger_prefix (integerBits (lenN : Int) 24 Bool.false)
      (integerBits (tcN : Int) 8 Bool.false ++
        (integerBits (flN : Int) 8 Bool.false ++
          (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0))))
    simp only [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega : lenN < 2 ^ 24)] at h
    simpa [hdrBits, List.append_assoc] using h
  · have h := matchInteger_prefix (integerBits (tcN : Int) 8 Bool.false)
      (integerBits (flN : Int) 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0)))
    simp only [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega : tcN < 2 ^ 8)] at h
    exact h
  · have h := matchInteger_prefix (integerBits (flN : Int) 8 Bool.false)
      (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0))
    simp only [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega : flN < 2 ^ 8)] at h
    exact h
  · have h := matchInteger_prefix (integerBits 0 1 Bool.false)
      (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0)
    simp only [integerBits_length] at h
    exact h
  · have h := matchInteger_prefix (integerBits (sidN : Int) 31 Bool.false) (toBits payload 0)
    simp only [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt (by omega : sidN < 2 ^ 31),
      ofBits_toBits_aligned] at h
    exact h

private theorem wire_mod8 (len tc fl sid : Int) (payload : ByteArray) :
    (hdrBits len tc fl sid ++ toBits payload 0).length % 8 = 0 := by
  rw [List.length_append, hdrBits_length, toBits_length_aligned]
  omega

private theorem wire_div8 (len tc fl sid : Int) (payload : ByteArray) :
    (hdrBits len tc fl sid ++ toBits payload 0).length / 8 = 9 + payload.size := by
  rw [List.length_append, hdrBits_length, toBits_length_aligned]
  omega

private theorem band_1_1 : Erlang.erlang.«band/2» (.integer 1) (.integer 1) = .ok (.integer 1) := rfl
private theorem band_1_8 : Erlang.erlang.«band/2» (.integer 1) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_0_8 : Erlang.erlang.«band/2» (.integer 0) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_4_8 : Erlang.erlang.«band/2» (.integer 4) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_4_32 : Erlang.erlang.«band/2» (.integer 4) (.integer 32) = .ok (.integer 0) := rfl
private theorem band_5_8 : Erlang.erlang.«band/2» (.integer 5) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_5_32 : Erlang.erlang.«band/2» (.integer 5) (.integer 32) = .ok (.integer 0) := rfl

private theorem validate_stream_id_pos (ty : String) (sn : Nat) (hpos : 0 < sn)
    (hty : ty = "data" ∨ ty = "headers" ∨ ty = "rst_stream") :
    Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom ty) (.integer sn) = .ok (.atom "ok") := by
  cases sn with
  | zero => omega
  | succ k =>
    rcases hty with rfl | rfl | rfl <;> rfl

private theorem validate_stream_id_settings_pos (sn : Nat) (hpos : 0 < sn) :
    Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom "settings") (.integer sn) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_frame"),
              (.atom "detail", .tuple #[.atom "invalid_stream_id", .atom "settings", .integer sn])]]) := by
  cases sn with
  | zero => omega
  | succ k => rfl

private theorem validate_header_length_data0 (len : Int) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "data") (.integer 0) (.integer len) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  rfl

private theorem validate_header_length_data1 (len : Int) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "data") (.integer 1) (.integer len) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  rfl

private theorem validate_header_length_headers4 (len : Nat) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "headers") (.integer 4) (.integer len) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_4_8, band_4_32]

private theorem validate_header_length_headers5 (len : Nat) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "headers") (.integer 5) (.integer len) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_5_8, band_5_32]

private theorem validate_header_length_settings_ack0 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "settings") (.integer 1) (.integer 0) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  rfl

private theorem validate_header_length_wu :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "window_update") (.integer 0) (.integer 4) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_rst :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "rst_stream") (.integer 0) (.integer 4) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_ping :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "ping") (.integer 1) (.integer 8) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_settings_ack_ne0 (len : Int) (hne : len ≠ 0) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "settings") (.integer 1) (.integer len) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_frame"),
              (.atom "detail", .atom "invalid_settings_ack")]]) := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_1_1, Elixir.Cordial.Error.«new/2», hne]
  rfl

private theorem validate_payload_data0 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "data") (.integer 0) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  rfl

private theorem validate_payload_data1 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "data") (.integer 1) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  rfl

private theorem validate_payload_headers4 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "headers") (.integer 4) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_4_8, band_4_32,
    Elixir.Cordial.Wire.HTTP2.«strip_priority/2»]

private theorem validate_payload_headers5 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "headers") (.integer 5) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_5_8, band_5_32,
    Elixir.Cordial.Wire.HTTP2.«strip_priority/2»]

private theorem validate_payload_settings_ack (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "settings") (.integer 1) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_1_1]

private theorem validate_payload_rst (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "rst_stream") (.integer 0) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  rfl

private theorem validate_payload_ping (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "ping") (.integer 1) p =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  rfl

theorem http2_data_roundtrip (stream_id payload end_stream : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_data_roundtrip:requires/3»
        stream_id payload end_stream = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_data_roundtrip:ensures/3»
        stream_id payload end_stream = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_data_roundtrip:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hsi, hs0⟩, hsmax⟩, hpbin⟩, hplen⟩, hbool⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  simp at hs0 hsmax hplen
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  have hsn_pos_nat : 0 < sn := by omega
  have hsn_le : (sn : Int) ≤ 2147483647 := hsmax
  have hsn_lt : sn < 2 ^ 31 := by omega
  have hsz_lt : pbytes.size < 2 ^ 24 := by omega
  have hfl_cases : end_stream = .atom "true" ∨ end_stream = .atom "false" := by
    cases end_stream <;> simp [Erlang.erlang.«is_boolean/1»] at hbool
    rename_i a
    by_cases ht : a = "true"
    · exact Or.inl (by simp [ht])
    · by_cases hf : a = "false"
      · exact Or.inr (by simp [hf])
      · simp [ht, hf] at hbool
  have hnot_big : ¬ (16777215 : Int) < (pbytes.size : Int) := by omega
  have hnot_lt9 : ¬ (9 + (pbytes.size : Int)) < 9 := by omega
  have hnot_lt_sz : ¬ (pbytes.size : Int) < (pbytes.size : Int) := by omega
  have hvsid := validate_stream_id_pos "data" sn hsn_pos_nat (Or.inl rfl)
  rcases hfl_cases with rfl | rfl
  · let frame : Lynx.Term :=
      .map [(.atom "type", .atom "data"), (.atom "flags", .integer 1),
        (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pbytes 0 (valid_aligned _))]
    let wire := ofBits (hdrBits pbytes.size 0 1 sn ++ toBits pbytes 0)
    have hdf : Elixir.Cordial.Wire.HTTP2.«data_frame/3» (.integer sn) (.bitstring pbytes 0 (valid_aligned _)) (.atom "true") = .ok frame := by
      simp [Elixir.Cordial.Wire.HTTP2.«data_frame/3», frame, hsn_pos_nat, hsn_le]
    have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys,
        Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        hvsid, validate_header_length_data1, validate_payload_data1,
        hsn_le, hnot_big, build_frame_bits, wire]
    have hmod := wire_mod8 pbytes.size 0 1 sn pbytes
    have hdiv := wire_div8 pbytes.size 0 1 sn pbytes
    have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 0 1 sn pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmt := matchTail_aligned_ba pbytes
    have hmb := matchBinary_all_ba pbytes
    have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
    have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
      simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
        is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
        hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
        Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
      simp [hnot_lt9, hnot_big, hvsid, validate_header_length_data1,
        validate_payload_data1, hnot_lt_sz, frame]
    have hdp : Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1» frame =
        .ok (.tuple #[.atom "ok", .bitstring pbytes 0 (valid_aligned _)]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_1_8, frame, Lynx.Term.getMapKeys, hsn_pos_nat, hsn_le]
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_data_roundtrip:ensures/3»,
      show Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) from rfl,
      hdf, henc, hdec, hdp, Erlang.erlang.«=:=/2_self»]
  · let frame : Lynx.Term :=
      .map [(.atom "type", .atom "data"), (.atom "flags", .integer 0),
        (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pbytes 0 (valid_aligned _))]
    let wire := ofBits (hdrBits pbytes.size 0 0 sn ++ toBits pbytes 0)
    have hdf : Elixir.Cordial.Wire.HTTP2.«data_frame/3» (.integer sn) (.bitstring pbytes 0 (valid_aligned _)) (.atom "false") = .ok frame := by
      simp [Elixir.Cordial.Wire.HTTP2.«data_frame/3», frame, hsn_pos_nat, hsn_le]
    have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys,
        Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        hvsid, validate_header_length_data0, validate_payload_data0,
        hsn_le, hnot_big, build_frame_bits, wire]
    have hmod := wire_mod8 pbytes.size 0 0 sn pbytes
    have hdiv := wire_div8 pbytes.size 0 0 sn pbytes
    have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 0 0 sn pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmt := matchTail_aligned_ba pbytes
    have hmb := matchBinary_all_ba pbytes
    have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
    have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
      simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
        is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
        hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
        Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
      simp [hnot_lt9, hnot_big, hvsid, validate_header_length_data0,
        validate_payload_data0, hnot_lt_sz, frame]
    have hdp : Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1» frame =
        .ok (.tuple #[.atom "ok", .bitstring pbytes 0 (valid_aligned _)]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_8, frame, Lynx.Term.getMapKeys, hsn_pos_nat, hsn_le]
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_data_roundtrip:ensures/3»,
      show Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) from rfl,
      hdf, henc, hdec, hdp, Erlang.erlang.«=:=/2_self»]

theorem http2_headers_roundtrip (stream_id header_block end_stream : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_headers_roundtrip:requires/3»
        stream_id header_block end_stream = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_headers_roundtrip:ensures/3»
        stream_id header_block end_stream = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_headers_roundtrip:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hsi, hs0⟩, hsmax⟩, hpbin⟩, hplen⟩, hbool⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  cases header_block <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  simp at hs0 hsmax hplen
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  have hsn_pos_nat : 0 < sn := by omega
  have hsn_le : (sn : Int) ≤ 2147483647 := hsmax
  have hsn_lt : sn < 2 ^ 31 := by omega
  have hsz_lt : pbytes.size < 2 ^ 24 := by omega
  have hfl_cases : end_stream = .atom "true" ∨ end_stream = .atom "false" := by
    cases end_stream <;> simp [Erlang.erlang.«is_boolean/1»] at hbool
    rename_i a
    by_cases ht : a = "true"
    · exact Or.inl (by simp [ht])
    · by_cases hf : a = "false"
      · exact Or.inr (by simp [hf])
      · simp [ht, hf] at hbool
  have hnot_big : ¬ (16777215 : Int) < (pbytes.size : Int) := by omega
  have hnot_lt9 : ¬ (9 + (pbytes.size : Int)) < 9 := by omega
  have hnot_lt_sz : ¬ (pbytes.size : Int) < (pbytes.size : Int) := by omega
  have hvsid := validate_stream_id_pos "headers" sn hsn_pos_nat (Or.inr (Or.inl rfl))
  rcases hfl_cases with rfl | rfl
  · let frame : Lynx.Term :=
      .map [(.atom "type", .atom "headers"), (.atom "flags", .integer 5),
        (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pbytes 0 (valid_aligned _))]
    let wire := ofBits (hdrBits pbytes.size 1 5 sn ++ toBits pbytes 0)
    have hhf : Elixir.Cordial.Wire.HTTP2.«headers_frame/3» (.integer sn)
        (.bitstring pbytes 0 (valid_aligned _)) (.atom "true") = .ok frame := by
      simp [Elixir.Cordial.Wire.HTTP2.«headers_frame/3», frame, hsn_pos_nat, hsn_le]
    have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys,
        Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        hvsid, validate_header_length_headers5, validate_payload_headers5,
        hsn_le, hnot_big, build_frame_bits, wire]
    have hmod := wire_mod8 pbytes.size 1 5 sn pbytes
    have hdiv := wire_div8 pbytes.size 1 5 sn pbytes
    have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 1 5 sn pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmt := matchTail_aligned_ba pbytes
    have hmb := matchBinary_all_ba pbytes
    have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
    have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
      simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
        is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
        hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
        Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
      simp [hnot_lt9, hnot_big, hvsid, validate_header_length_headers5,
        validate_payload_headers5, hnot_lt_sz, frame]
    have hdh : Elixir.Cordial.Wire.HTTP2.«decode_headers_payload/1» frame =
        .ok (.tuple #[.atom "ok", .bitstring pbytes 0 (valid_aligned _)]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«decode_headers_payload/1»,
        Elixir.Cordial.Wire.HTTP2.«strip_priority/2»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_5_8, band_5_32,
        frame, Lynx.Term.getMapKeys, hsn_pos_nat, hsn_le]
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_headers_roundtrip:ensures/3»,
      show Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) from rfl,
      hhf, henc, hdec, hdh, Erlang.erlang.«=:=/2_self»]
  · let frame : Lynx.Term :=
      .map [(.atom "type", .atom "headers"), (.atom "flags", .integer 4),
        (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pbytes 0 (valid_aligned _))]
    let wire := ofBits (hdrBits pbytes.size 1 4 sn ++ toBits pbytes 0)
    have hhf : Elixir.Cordial.Wire.HTTP2.«headers_frame/3» (.integer sn)
        (.bitstring pbytes 0 (valid_aligned _)) (.atom "false") = .ok frame := by
      simp [Elixir.Cordial.Wire.HTTP2.«headers_frame/3», frame, hsn_pos_nat, hsn_le]
    have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys,
        Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        hvsid, validate_header_length_headers4, validate_payload_headers4,
        hsn_le, hnot_big, build_frame_bits, wire]
    have hmod := wire_mod8 pbytes.size 1 4 sn pbytes
    have hdiv := wire_div8 pbytes.size 1 4 sn pbytes
    have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 1 4 sn pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmt := matchTail_aligned_ba pbytes
    have hmb := matchBinary_all_ba pbytes
    have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
    have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
      simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
        Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
        is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
        hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
        Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
        Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
      simp [hnot_lt9, hnot_big, hvsid, validate_header_length_headers4,
        validate_payload_headers4, hnot_lt_sz, frame]
    have hdh : Elixir.Cordial.Wire.HTTP2.«decode_headers_payload/1» frame =
        .ok (.tuple #[.atom "ok", .bitstring pbytes 0 (valid_aligned _)]) := by
      simp [Elixir.Cordial.Wire.HTTP2.«decode_headers_payload/1»,
        Elixir.Cordial.Wire.HTTP2.«strip_priority/2»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_4_8, band_4_32,
        frame, Lynx.Term.getMapKeys, hsn_pos_nat, hsn_le]
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_headers_roundtrip:ensures/3»,
      show Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) from rfl,
      hhf, henc, hdec, hdh, Erlang.erlang.«=:=/2_self»]

theorem http2_settings_ack_roundtrip (max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_settings_ack_roundtrip:requires/1»
        max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_settings_ack_roundtrip:ensures/1»
        max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_settings_ack_roundtrip:requires/1»] at requires
  rcases requires with ⟨hmi, hm0⟩
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmi
  rename_i m
  simp at hm0
  let empty : ByteArray := ⟨#[]⟩
  have hempty_sz : empty.size = 0 := rfl
  let frame_in : Lynx.Term :=
    .map [(.atom "flags", .integer 1),
      (.atom "payload", .bitstring empty 0 (valid_aligned _)),
      (.atom "stream_id", .integer 0),
      (.atom "type", .atom "settings")]
  let frame_out : Lynx.Term :=
    .map [(.atom "type", .atom "settings"), (.atom "flags", .integer 1),
      (.atom "stream_id", .integer 0), (.atom "payload", .bitstring empty 0 (valid_aligned _))]
  let wire := ofBits (hdrBits 0 4 1 0 ++ toBits empty 0)
  have hsf : Elixir.Cordial.Wire.HTTP2.«settings_ack_frame/0» = .ok frame_in := rfl
  have hnot_big : ¬ (m < 0) := by omega
  have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/2» frame_in (.integer m) =
      .ok (.tuple #[.atom "ok", wire]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame_in, hempty_sz, Lynx.Term.getMapKeys,
      Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      validate_header_length_settings_ack0, validate_payload_settings_ack,
      hm0, hnot_big, build_frame_bits, wire]
  have hmod := wire_mod8 0 4 1 0 empty
  have hdiv := wire_div8 0 4 1 0 empty
  have ⟨hm0_b, hm1, hm2, hm3, hm4⟩ := match_frame_header 0 4 1 0 empty (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba empty
  have hmb : matchBinary (.bitstring empty 0 (valid_aligned _)) (.integer 0) 8 =
      some (.bitstring empty 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) :=
    matchBinary_all_ba empty
  have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/2» wire (.integer m) =
      .ok (.tuple #[.atom "ok", frame_out]) := by
    simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv, hempty_sz,
      hm0_b, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb]
    simp [hempty_sz, matchTail_aligned_ba ⟨#[]⟩, hm0, hnot_big,
      Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      validate_header_length_settings_ack0, validate_payload_settings_ack, frame_out, empty]
  have heq : Erlang.erlang.«=:=/2» (.tuple #[.atom "ok", frame_out])
      (.tuple #[.atom "ok", frame_in]) = .ok Lynx.Term.true := rfl
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_settings_ack_roundtrip:ensures/1»,
    hsf, henc, hdec, heq]

theorem http2_window_update_roundtrip (stream_id increment : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_window_update_roundtrip:requires/2»
        stream_id increment = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_window_update_roundtrip:ensures/2»
        stream_id increment = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_window_update_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hsi, hs0⟩, hsmax⟩, hii⟩, hi0⟩, himax⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  cases increment <;> simp [Erlang.erlang.«is_integer/1»] at hii
  rename_i inc
  simp at hs0 hsmax hi0 himax
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨incn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ inc)
  have hsn_le : (sn : Int) ≤ 2147483647 := hsmax
  have hinc_pos_nat : 0 < incn := by omega
  have hinc_le : (incn : Int) ≤ 2147483647 := himax
  have hsn_lt : sn < 2 ^ 31 := by omega
  have hinc_lt : incn < 2 ^ 31 := by omega
  let pbits : List Bool := integerBits 0 1 Bool.false ++ integerBits incn 31 Bool.false
  have hpbits_len : pbits.length = 32 := by simp [pbits]
  have hpbits_mod8 : pbits.length % 8 = 0 := by omega
  let pba : ByteArray := pack pbits
  have hpba_sz : pba.size = 4 := by simp [pba, hpbits_len]
  have hpterm : ofBits pbits = .bitstring pba 0 (valid_aligned _) := ofBitsAligned pbits hpbits_mod8
  have hmi_p0 : matchInteger (.bitstring pba 0 (valid_aligned _)) (.integer 1) 1 Bool.false Bool.false =
      some (.integer 0, ofBits (integerBits incn 31 Bool.false)) := by
    rw [← hpterm]
    have h := matchInteger_prefix (integerBits 0 1 Bool.false) (integerBits incn 31 Bool.false)
    simp only [integerBits_length] at h
    exact h
  have hmi_p1 : matchInteger (ofBits (integerBits incn 31 Bool.false)) (.integer 31) 1 Bool.false Bool.false =
      some (.integer incn, ofBits []) := by
    have h := matchInteger_prefix (integerBits incn 31 Bool.false) []
    simp only [List.append_nil, integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hinc_lt] at h
    exact h
  have hme0 : matchEnd (ofBits []) = Bool.true := by decide
  have hvp_wu : Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
      (.atom "window_update") (.integer 0) (.bitstring pba 0 (valid_aligned _)) =
      .ok (.atom "ok") := by
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    simp [hmi_p0, hmi_p1, hme0, Lynx.Term.Bitstring.extract, hinc_pos_nat]
  have hvsid_wu : Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom "window_update") (.integer sn) =
      .ok (.atom "ok") := by
    cases sn <;> rfl
  let frame : Lynx.Term :=
    .map [(.atom "type", .atom "window_update"), (.atom "flags", .integer 0),
      (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pba 0 (valid_aligned _))]
  let wire := ofBits (hdrBits 4 8 0 sn ++ toBits pba 0)
  have hwf : Elixir.Cordial.Wire.HTTP2.«window_update_frame/2» (.integer sn) (.integer incn) = .ok frame := by
    simp only [Elixir.Cordial.Wire.HTTP2.«window_update_frame/2»,
      Erlang.erlang.«is_integer/1», integerSegment, Except.bind, frame]
    simp [hsn_le, hinc_pos_nat, hinc_le, append_bits,
      show ofBits (integerBits 0 1 Bool.false ++ integerBits incn 31 Bool.false) =
        .bitstring pba 0 (valid_aligned _) from hpterm]
  have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys, hpba_sz,
      Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      hvsid_wu, validate_header_length_wu, hvp_wu, hsn_le, build_frame_bits, wire]
  have hmod := wire_mod8 4 8 0 sn pba
  have hdiv := wire_div8 4 8 0 sn pba
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header 4 8 0 sn pba (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba pba
  have hmb : matchBinary (.bitstring pba 0 (valid_aligned _)) (.integer 4) 8 =
      some (.bitstring pba 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
    simpa [hpba_sz] using matchBinary_all_ba pba
  have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
  have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
    simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv, hpba_sz,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
    simp [hpba_sz, hvsid_wu, validate_header_length_wu, hvp_wu, frame]
  have hdwu : Elixir.Cordial.Wire.HTTP2.«decode_window_update/1» frame =
      .ok (.tuple #[.atom "ok", .integer incn]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«decode_window_update/1», frame, Lynx.Term.getMapKeys,
      hmi_p0, hmi_p1, hme0, Lynx.Term.Bitstring.extract, hsn_le, hinc_pos_nat]
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_window_update_roundtrip:ensures/2»,
    hwf, henc, hdec, hdwu, Erlang.erlang.«=:=/2_self»]

theorem http2_rst_stream_roundtrip (stream_id error_code : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_rst_stream_roundtrip:requires/2»
        stream_id error_code = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_rst_stream_roundtrip:ensures/2»
        stream_id error_code = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rst_stream_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hsi, hs0⟩, hsmax⟩, hei⟩, he0⟩, hemax⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  cases error_code <;> simp [Erlang.erlang.«is_integer/1»] at hei
  rename_i ec
  simp at hs0 hsmax he0 hemax
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  obtain ⟨ecn, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  have hsn_pos_nat : 0 < sn := by omega
  have hsn_le : (sn : Int) ≤ 2147483647 := hsmax
  have hecn_le : (ecn : Int) ≤ 4294967295 := hemax
  have hsn_lt : sn < 2 ^ 31 := by omega
  have hecn_lt : ecn < 2 ^ 32 := by omega
  have hvsid := validate_stream_id_pos "rst_stream" sn hsn_pos_nat (Or.inr (Or.inr rfl))
  let pbits : List Bool := integerBits ecn 32 Bool.false
  have hpbits_len : pbits.length = 32 := by simp [pbits]
  have hpbits_mod8 : pbits.length % 8 = 0 := by omega
  let pba : ByteArray := pack pbits
  have hpba_sz : pba.size = 4 := by simp [pba, hpbits_len]
  have hpterm : ofBits pbits = .bitstring pba 0 (valid_aligned _) := ofBitsAligned pbits hpbits_mod8
  have hmi_ec : matchInteger (.bitstring pba 0 (valid_aligned _)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer ecn, ofBits []) := by
    rw [← hpterm]
    have h := matchInteger_prefix (integerBits ecn 32 Bool.false) []
    simp only [List.append_nil, integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hecn_lt] at h
    exact h
  have hme0 : matchEnd (ofBits []) = Bool.true := by decide
  let frame : Lynx.Term :=
    .map [(.atom "type", .atom "rst_stream"), (.atom "flags", .integer 0),
      (.atom "stream_id", .integer sn), (.atom "payload", .bitstring pba 0 (valid_aligned _))]
  let wire := ofBits (hdrBits 4 3 0 sn ++ toBits pba 0)
  have hrf : Elixir.Cordial.Wire.HTTP2.«rst_stream_frame/2» (.integer sn) (.integer ecn) = .ok frame := by
    simp only [Elixir.Cordial.Wire.HTTP2.«rst_stream_frame/2»,
      Erlang.erlang.«is_integer/1», integerSegment, frame]
    simp [hsn_pos_nat, hsn_le, hecn_le, show ofBits (integerBits ecn 32 Bool.false) =
      .bitstring pba 0 (valid_aligned _) from hpterm]
  have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys, hpba_sz,
      Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      hvsid, validate_header_length_rst, validate_payload_rst,
      hsn_le, build_frame_bits, wire]
  have hmod := wire_mod8 4 3 0 sn pba
  have hdiv := wire_div8 4 3 0 sn pba
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header 4 3 0 sn pba (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba pba
  have hmb : matchBinary (.bitstring pba 0 (valid_aligned _)) (.integer 4) 8 =
      some (.bitstring pba 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
    simpa [hpba_sz] using matchBinary_all_ba pba
  have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
  have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
    simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv, hpba_sz,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
    simp [hpba_sz, hvsid, validate_header_length_rst, validate_payload_rst, frame]
  have hdr : Elixir.Cordial.Wire.HTTP2.«decode_rst_stream/1» frame =
      .ok (.tuple #[.atom "ok", .integer ecn]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«decode_rst_stream/1», frame, Lynx.Term.getMapKeys,
      hmi_ec, hme0, Lynx.Term.Bitstring.extract, hsn_pos_nat, hsn_le]
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rst_stream_roundtrip:ensures/2»,
    hrf, henc, hdec, hdr, Erlang.erlang.«=:=/2_self»]

theorem http2_ping_ack_roundtrip (ping_data : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_ping_ack_roundtrip:requires/1»
        ping_data = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_ping_ack_roundtrip:ensures/1»
        ping_data = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_ping_ack_roundtrip:requires/1»] at requires
  rcases requires with ⟨hpbin, hplen⟩
  cases ping_data <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  simp at hplen
  have hsz : pbytes.size = 8 := by omega
  let frame : Lynx.Term :=
    .map [(.atom "type", .atom "ping"), (.atom "flags", .integer 1),
      (.atom "stream_id", .integer 0), (.atom "payload", .bitstring pbytes 0 (valid_aligned _))]
  let wire := ofBits (hdrBits 8 6 1 0 ++ toBits pbytes 0)
  have hpf : Elixir.Cordial.Wire.HTTP2.«ping_ack_frame/1» (.bitstring pbytes 0 (valid_aligned _)) = .ok frame := by
    simp [Elixir.Cordial.Wire.HTTP2.«ping_ack_frame/1», frame, hsz]
  have henc : Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«encode_frame/2», frame, Lynx.Term.getMapKeys, hsz,
      Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      validate_header_length_ping, validate_payload_ping,
      build_frame_bits, wire]
  have hmod := wire_mod8 8 6 1 0 pbytes
  have hdiv := wire_div8 8 6 1 0 pbytes
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header 8 6 1 0 pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba pbytes
  have hmb : matchBinary (.bitstring pbytes 0 (valid_aligned _)) (.integer 8) 8 =
      some (.bitstring pbytes 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
    simpa [hsz] using matchBinary_all_ba pbytes
  have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
  have hdec : Elixir.Cordial.Wire.HTTP2.«decode_frame/1» wire = .ok (.tuple #[.atom "ok", frame]) := by
    simp only [wire, Elixir.Cordial.Wire.HTTP2.«decode_frame/1»,
      Elixir.Cordial.Wire.HTTP2.«decode_frame/2»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv, hsz,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
    simp [hsz, Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      validate_header_length_ping, validate_payload_ping, frame]
  have hmt8 : matchTail (.bitstring pbytes 0 (valid_aligned _)) (.integer 8) 8 = Bool.true := by
    simp [matchTail, bitSize, hsz]
  have hdp : Elixir.Cordial.Wire.HTTP2.«decode_ping/1» frame =
      .ok (.tuple #[.atom "ok", .bitstring pbytes 0 (valid_aligned _)]) := by
    simp [Elixir.Cordial.Wire.HTTP2.«decode_ping/1», frame, Lynx.Term.getMapKeys, hmt8]
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_ping_ack_roundtrip:ensures/1»,
    show Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) from rfl,
    hpf, henc, hdec, hdp, Erlang.erlang.«=:=/2_self»]

theorem http2_rejects_settings_ack_with_payload (payload : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_ack_with_payload:requires/1»
        payload = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_ack_with_payload:ensures/1»
        payload = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_ack_with_payload:requires/1»] at requires
  rcases requires with ⟨⟨hpbin, hpos⟩, hmax⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  simp at hpos hmax
  have hsz_lt : pbytes.size < 2 ^ 24 := by omega
  have hnot_lt9 : ¬ (9 + (pbytes.size : Int)) < 9 := by omega
  have hnot_big : ¬ (16777215 : Int) < (pbytes.size : Int) := by omega
  have hne0 : (pbytes.size : Int) ≠ 0 := by
    intro hz
    apply hpos
    rcases pbytes with ⟨⟨pbs⟩⟩
    have hlen0 : pbs.length = 0 := by
      have : (pbs.length : Int) = 0 := by simpa [ByteArray.size] using hz
      omega
    have : pbs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst this
    rfl
  have hmod := wire_mod8 pbytes.size 4 1 0 pbytes
  have hdiv := wire_div8 pbytes.size 4 1 0 pbytes
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 4 1 0 pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba pbytes
  have htake : Elixir.Cordial.Wire.HTTP2.«take_raw/1» (ofBits (hdrBits pbytes.size 4 1 0 ++ toBits pbytes 0)) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_frame"),
              (.atom "detail", .atom "invalid_settings_ack")]]) := by
    simp only [Elixir.Cordial.Wire.HTTP2.«take_raw/1»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»]
    simp [hnot_lt9, hnot_big, Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      validate_header_length_settings_ack_ne0 _ hne0]
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_ack_with_payload:ensures/1»
  change (do
    let _2 ← Erlang.erlang.«byte_size/1» (.bitstring pbytes 0 (valid_aligned _))
    let _3 ← Except.bind (integerSegment _2 (.integer 24) 1 Bool.false) (fun s0 =>
      Except.bind (Except.bind (integerSegment (.integer 4) (.integer 8) 1 Bool.false) (fun s1 =>
        Except.bind (Except.bind (integerSegment (.integer 1) (.integer 8) 1 Bool.false) (fun s2 =>
          Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
            Except.bind (Except.bind (integerSegment (.integer 0) (.integer 31) 1 Bool.false) (fun s4 =>
              Except.bind (binarySegment (.bitstring pbytes 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                append s4 t)))
              (fun t => append s3 t)))
            (fun t => append s2 t)))
          (fun t => append s1 t)))
        (fun t => append s0 t))
    let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
    let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_settings_ack")
    Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) = .ok Lynx.Term.true
  have hstep1 :
      (do
        let _2 ← Erlang.erlang.«byte_size/1» (.bitstring pbytes 0 (valid_aligned _))
        let _3 ← Except.bind (integerSegment _2 (.integer 24) 1 Bool.false) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer 4) (.integer 8) 1 Bool.false) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer 1) (.integer 8) 1 Bool.false) (fun s2 =>
              Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
                Except.bind (Except.bind (integerSegment (.integer 0) (.integer 31) 1 Bool.false) (fun s4 =>
                  Except.bind (binarySegment (.bitstring pbytes 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                    append s4 t)))
                  (fun t => append s3 t)))
                (fun t => append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t))
        let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
        let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_settings_ack")
        Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) =
      (do
        let _3 ← .ok (ofBits (hdrBits pbytes.size 4 1 0 ++ toBits pbytes 0))
        let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
        let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_settings_ack")
        Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) := by
    rw [byte_size_ba]
    change (Except.bind (Except.bind (integerSegment (.integer pbytes.size) (.integer 24) 1 Bool.false) _) _) = _
    rw [build_frame_bits]
    rfl
  rw [hstep1]
  simp [htake, Elixir.Cordial.Error.«new/2»]

theorem http2_rejects_oversized (stream_id payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_oversized:requires/3»
        stream_id payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_oversized:ensures/3»
        stream_id payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_oversized:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨hsi, hs0⟩, hsmax⟩, hpbin⟩, hmi⟩, hm0⟩, hover⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmi
  rename_i maxSz
  simp at hs0 hsmax hm0 hover
  have hsge0 : (0 : Int) ≤ s := by omega
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_oversized:ensures/3»,
    Elixir.Cordial.Wire.HTTP2.«data_frame/2»,
    Elixir.Cordial.Wire.HTTP2.«data_frame/3»,
    Elixir.Cordial.Wire.HTTP2.«encode_frame/2»,
    Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
    Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
    Elixir.Cordial.Error.«new/2»,
    Lynx.Term.getMapKeys, hs0, hsge0, hsmax, hm0, hover]

theorem http2_take_raw_incomplete_header (buf max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_take_raw_incomplete_header:requires/2»
        buf max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_take_raw_incomplete_header:ensures/2»
        buf max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_take_raw_incomplete_header:requires/2»] at requires
  rcases requires with ⟨⟨⟨hbin, hlt9⟩, hmi⟩, hm0⟩
  cases buf <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bytes trail valid
  have htr0 : trail = 0 := by
    rcases trail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst htr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmi
  rename_i maxSz
  simp at hm0 hlt9
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_take_raw_incomplete_header:ensures/2»,
    Elixir.Cordial.Wire.HTTP2.«take_raw/2», hm0, hlt9, Erlang.erlang.«=:=/2_self»]

theorem http2_rejects_data_stream_zero (payload : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_data_stream_zero:requires/1»
        payload = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_data_stream_zero:ensures/1»
        payload = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_data_stream_zero:requires/1»] at requires
  rcases requires with ⟨hpbin, hmax⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  simp at hmax
  have hsz_lt : pbytes.size < 2 ^ 24 := by omega
  have hnot_lt9 : ¬ (9 + (pbytes.size : Int)) < 9 := by omega
  have hnot_big : ¬ (16777215 : Int) < (pbytes.size : Int) := by omega
  have hmod := wire_mod8 pbytes.size 0 0 0 pbytes
  have hdiv := wire_div8 pbytes.size 0 0 0 pbytes
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header pbytes.size 0 0 0 pbytes (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba pbytes
  have htake : Elixir.Cordial.Wire.HTTP2.«take_raw/1» (ofBits (hdrBits pbytes.size 0 0 0 ++ toBits pbytes 0)) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_frame"),
              (.atom "detail", .tuple #[.atom "invalid_stream_id", .atom "data", .integer 0])]]) := by
    simp only [Elixir.Cordial.Wire.HTTP2.«take_raw/1»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»]
    simp [hnot_lt9, hnot_big, Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
      Elixir.Cordial.Error.«new/2»]
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_data_stream_zero:ensures/1»
  have hstep1 :
      (do
        let _2 ← Erlang.erlang.«byte_size/1» (.bitstring pbytes 0 (valid_aligned _))
        let _3 ← Except.bind (integerSegment _2 (.integer 24) 1 Bool.false) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer 0) (.integer 8) 1 Bool.false) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer 0) (.integer 8) 1 Bool.false) (fun s2 =>
              Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
                Except.bind (Except.bind (integerSegment (.integer 0) (.integer 31) 1 Bool.false) (fun s4 =>
                  Except.bind (binarySegment (.bitstring pbytes 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                    append s4 t)))
                  (fun t => append s3 t)))
                (fun t => append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t))
        let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
        let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame")
          (.tuple #[.atom "invalid_stream_id", .atom "data", .integer 0])
        Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) =
      (do
        let _3 ← .ok (ofBits (hdrBits pbytes.size 0 0 0 ++ toBits pbytes 0))
        let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
        let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame")
          (.tuple #[.atom "invalid_stream_id", .atom "data", .integer 0])
        Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) := by
    rw [byte_size_ba]
    change (Except.bind (Except.bind (integerSegment (.integer pbytes.size) (.integer 24) 1 Bool.false) _) _) = _
    rw [build_frame_bits]
    rfl
  change (do
    let _2 ← Erlang.erlang.«byte_size/1» (.bitstring pbytes 0 (valid_aligned _))
    let _3 ← Except.bind (integerSegment _2 (.integer 24) 1 Bool.false) _
    let _4 ← Elixir.Cordial.Wire.HTTP2.«take_raw/1» _3
    let _1 ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame")
      (.tuple #[.atom "invalid_stream_id", .atom "data", .integer 0])
    Erlang.erlang.«=:=/2» _4 (.tuple #[.atom "error", _1])) = .ok Lynx.Term.true
  rw [hstep1]
  simp [htake, Elixir.Cordial.Error.«new/2»]

theorem http2_rejects_settings_nonzero_stream (stream_id : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_nonzero_stream:requires/1»
        stream_id = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_nonzero_stream:ensures/1»
        stream_id = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_nonzero_stream:requires/1»] at requires
  rcases requires with ⟨⟨hsi, hs0⟩, hsmax⟩
  cases stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hsi
  rename_i s
  simp at hs0 hsmax
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  have hsn_pos_nat : 0 < sn := by omega
  have hsn_lt : sn < 2 ^ 31 := by omega
  have hvsid := validate_stream_id_settings_pos sn hsn_pos_nat
  let empty : ByteArray := ⟨#[]⟩
  have hempty_sz : empty.size = 0 := rfl
  have hbuild :
      Except.bind (integerSegment (.integer 0) (.integer 24) 1 Bool.false) (fun s0 =>
        Except.bind (Except.bind (integerSegment (.integer 4) (.integer 8) 1 Bool.false) (fun s1 =>
          Except.bind (Except.bind (integerSegment (.integer 0) (.integer 8) 1 Bool.false) (fun s2 =>
            Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
              Except.bind (integerSegment (.integer sn) (.integer 31) 1 Bool.false) (fun t =>
                append s3 t)))
              (fun t => append s2 t)))
            (fun t => append s1 t)))
          (fun t => append s0 t)) =
        .ok (ofBits (hdrBits 0 4 0 sn ++ toBits empty 0)) := by
    have he : toBits empty 0 = [] := rfl
    simp [integerSegment, Except.bind, append_bits, hdrBits, he]
  have hmod := wire_mod8 0 4 0 sn empty
  have hdiv := wire_div8 0 4 0 sn empty
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header 0 4 0 sn empty (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba empty
  have htake : Elixir.Cordial.Wire.HTTP2.«take_raw/1» (ofBits (hdrBits 0 4 0 sn ++ toBits empty 0)) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_frame"),
              (.atom "detail", .tuple #[.atom "invalid_stream_id", .atom "settings", .integer sn])]]) := by
    simp only [Elixir.Cordial.Wire.HTTP2.«take_raw/1»,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ofBits _ hmod, byte_size_ofBits _ hmod, hdiv, hempty_sz,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1»,
      Elixir.Cordial.Wire.HTTP2.«validate_header/5»]
    simp [hvsid]
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«http2_rejects_settings_nonzero_stream:ensures/1»
  rw [hbuild]
  simp [htake, Elixir.Cordial.Error.«new/2»]

end HTTP2Proofs
