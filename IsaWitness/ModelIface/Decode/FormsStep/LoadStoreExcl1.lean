/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstRouting IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts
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
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1

namespace LDXR

abbrev form : Form := .«ldxr_aarch64_instrs_memory_exclusive_single»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 137183#20 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single false (dsz x) (dsz x) .MemOp_LOAD x.Rn.toNat false
      (dsz x) false false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg false (dsz x) (dsz x) x.Rn x.Rt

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
  show encode x &&& 0xBFFFFC00#32 = 0x885F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x885F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨10, by change 10 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 586) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFFFFC00#32 0x885F7C00#32 none 586 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 586 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldxr_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldxr_aarch64_instrs_memory_exclusive_single body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact exclLoadSingle_run false 32 32 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5
        s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact exclLoadSingle_run false 64 64 64 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5
        s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDXR

namespace LDXRB


abbrev form : Form := .«ldxrb_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 137183#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x085F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single false 8 8 .MemOp_LOAD x.Rn.toNat false 32 false
      false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg false 8 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x085F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨11, by change 11 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 587) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x085F7C00#32 none 587 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 587 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldxrb_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldxrb_aarch64_instrs_memory_exclusive_single body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact exclLoadSingle_run false 8 8 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDXRB

namespace LDXRH


abbrev form : Form := .«ldxrh_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1185759#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x485F7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single false 16 16 .MemOp_LOAD x.Rn.toNat false 32 false
      false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg false 16 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x485F7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨12, by change 12 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 588) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x485F7C00#32 none 588 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 588 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldxrh_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldxrh_aarch64_instrs_memory_exclusive_single body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact exclLoadSingle_run false 16 16 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s
      hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDXRH

namespace LDAXR

abbrev form : Form := .«ldaxr_aarch64_instrs_memory_exclusive_single»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 137215#20 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single true (dsz x) (dsz x) .MemOp_LOAD x.Rn.toNat false
      (dsz x) false false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg true (dsz x) (dsz x) x.Rn x.Rt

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
  show encode x &&& 0xBFFFFC00#32 = 0x885FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x885FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨7, by change 7 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 583) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFFFFC00#32 0x885FFC00#32 none 583 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 583 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldaxr_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldaxr_aarch64_instrs_memory_exclusive_single body dsz
  have h31 := int_bne31 x.Rn.toNat
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [body, prog, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact exclLoadSingle_run true 32 32 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s
        hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact exclLoadSingle_run true 64 64 64 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s
        hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAXR

namespace LDAXRB


abbrev form : Form := .«ldaxrb_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 137215#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x085FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single true 8 8 .MemOp_LOAD x.Rn.toNat false 32 false
      false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg true 8 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x085FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨8, by change 8 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 584) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x085FFC00#32 none 584 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 584 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldaxrb_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldaxrb_aarch64_instrs_memory_exclusive_single body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact exclLoadSingle_run true 8 8 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAXRB

namespace LDAXRH


abbrev form : Form := .«ldaxrh_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1185791#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x485FFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_exclusive_single true 16 16 .MemOp_LOAD x.Rn.toNat false 32 false
      false 31 x.Rt.toNat 31 (x.Rn.toNat != 31)

def prog (x : Fields) : Prog := exclLoadSingleProg true 16 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x485FFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨9, by change 9 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 585) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFFFFC00#32 0x485FFC00#32 none 585 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 585 arm pinned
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
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldaxrh_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  unfold decode_ldaxrh_aarch64_instrs_memory_exclusive_single body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact exclLoadSingle_run true 16 16 32 (by decide) (by decide) (by decide) x.Rn 31#5 x.Rt 31#5 s
      hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAXRH

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl1
