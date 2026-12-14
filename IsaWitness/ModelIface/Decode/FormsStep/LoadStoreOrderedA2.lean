/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstRouting IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2

namespace LDAPRH


abbrev form : Form := .«ldaprh_aarch64_instrs_memory_ordered_rcpc»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1978352#22 +++ x.Rn +++ x.Rt

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFFFFC00#32 = 0x78BFC000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered_rcpc 16 x.Rn.toNat 0 32 x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := rcpcLoadProg 16 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x78BFC000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨6, by change 6 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 554) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x78BFC000#32 none 554 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 554 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_ldaprh_aarch64_instrs_memory_ordered_rcpc (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rs, h_size, hb16,
      hb17, hb18, hb19, hb20, BitVec.reduceBEq, bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldaprh_aarch64_instrs_memory_ordered_rcpc body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact rcpcLoad_run 16 32 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAPRH

namespace STLR

abbrev form : Form := .«stlr_aarch64_instrs_memory_ordered»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 141311#20 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered (dsz x) false .MemOp_STORE x.Rn.toNat 0 (dsz x) false
      x.Rt.toNat (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg (dsz x) false x.Rn x.Rt 0

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFFFFC00#32 = 0x889FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x889FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨27, by change 27 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 575) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0x889FFC00#32 none 575 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 575 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stlr_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x) 0
      5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stlr_aarch64_instrs_memory_ordered body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte];
        rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte];
        rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact orderedStore_run 32 (by decide) false x.Rn x.Rt 0 32 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact orderedStore_run 64 (by decide) false x.Rn x.Rt 0 64 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLR

namespace STLRB

abbrev form : Form := .«stlrb_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 141311#22 +++ x.Rn +++ x.Rt

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 8 false .MemOp_STORE x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg 8 false x.Rn x.Rt 0

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFFFFC00#32 = 0x089FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x089FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by
    change 4 < 9; decide
  let arm := List.get segments[4] ⟨1, by change 1 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 577) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x089FFC00#32 none 577 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 577 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stlrb_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stlrb_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedStore_run 8 (by decide) false x.Rn x.Rt 0 32 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLRB

namespace STLRH


abbrev form : Form := .«stlrh_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1189887#22 +++ x.Rn +++ x.Rt

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFFFFC00#32 = 0x489FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 16 false .MemOp_STORE x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg 16 false x.Rn x.Rt 0

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x489FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by
    change 4 < 9; decide
  let arm := List.get segments[4] ⟨2, by change 2 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 578) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x489FFC00#32 none 578 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 578 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stlrh_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stlrh_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedStore_run 16 (by decide) false x.Rn x.Rt 0 32 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLRH

namespace STLLR


abbrev form : Form := .«stllr_aarch64_instrs_memory_ordered»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 141279#20 +++ x.Rn +++ x.Rt

private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFFFFC00#32 = 0x889F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered (dsz x) true .MemOp_STORE x.Rn.toNat 0 (dsz x) false
      x.Rt.toNat (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg (dsz x) true x.Rn x.Rt 0

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x889F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨24, by change 24 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 572) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0x889F7C00#32 none 572 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 572 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stllr_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stllr_aarch64_instrs_memory_ordered body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte];
        rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte];
        rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact orderedStore_run 32 (by decide) true x.Rn x.Rt 0 32 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact orderedStore_run 64 (by decide) true x.Rn x.Rt 0 64 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLLR

namespace STLLRB


abbrev form : Form := .«stllrb_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 141279#22 +++ x.Rn +++ x.Rt

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFFFFC00#32 = 0x089F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 8 true .MemOp_STORE x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg 8 true x.Rn x.Rt 0

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x089F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨25, by change 25 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 573) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x089F7C00#32 none 573 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 573 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stllrb_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stllrb_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedStore_run 8 (by decide) true x.Rn x.Rt 0 32 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLLRB

namespace STLLRH


abbrev form : Form := .«stllrh_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1189855#22 +++ x.Rn +++ x.Rt

private theorem field_Rn (x : Fields) : (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFFFFC00#32 = 0x489F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 16 true .MemOp_STORE x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedStoreProg 16 true x.Rn x.Rt 0

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x489F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨26, by change 26 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 574) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x489F7C00#32 none 574 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 574 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  have hb10 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 10]) = 1#1 :=
      bit_join1_eq_one 10 (by decide) (sliceOfMask (lo := 10) (len := 1) pinned (by decide))
  have hb11 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 11]) = 1#1 :=
      bit_join1_eq_one 11 (by decide) (sliceOfMask (lo := 11) (len := 1) pinned (by decide))
  have hb12 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 12]) = 1#1 :=
      bit_join1_eq_one 12 (by decide) (sliceOfMask (lo := 12) (len := 1) pinned (by decide))
  have hb13 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 13]) = 1#1 :=
      bit_join1_eq_one 13 (by decide) (sliceOfMask (lo := 13) (len := 1) pinned (by decide))
  have hb14 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 14]) = 1#1 :=
      bit_join1_eq_one 14 (by decide) (sliceOfMask (lo := 14) (len := 1) pinned (by decide))
  have hb16 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 16]) = 1#1 :=
      bit_join1_eq_one 16 (by decide) (sliceOfMask (lo := 16) (len := 1) pinned (by decide))
  have hb17 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 17]) = 1#1 :=
      bit_join1_eq_one 17 (by decide) (sliceOfMask (lo := 17) (len := 1) pinned (by decide))
  have hb18 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 18]) = 1#1 :=
      bit_join1_eq_one 18 (by decide) (sliceOfMask (lo := 18) (len := 1) pinned (by decide))
  have hb19 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 19]) = 1#1 :=
      bit_join1_eq_one 19 (by decide) (sliceOfMask (lo := 19) (len := 1) pinned (by decide))
  have hb20 : BitVec.setWidth 1 (BitVec.join1 [BitVec.access (encode x) 20]) = 1#1 :=
      bit_join1_eq_one 20 (by decide) (sliceOfMask (lo := 20) (len := 1) pinned (by decide))
  change (if _ then _ else decode_stllrh_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_stllrh_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedStore_run 16 (by decide) true x.Rn x.Rt 0 32 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end STLLRH

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA2
