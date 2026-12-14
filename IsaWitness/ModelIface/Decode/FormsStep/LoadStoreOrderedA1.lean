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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1

namespace LDAR

abbrev form : Form := .«ldar_aarch64_instrs_memory_ordered»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 145407#20 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered (dsz x) false .MemOp_LOAD x.Rn.toNat 0 (dsz x) false
      x.Rt.toNat (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg (dsz x) (dsz x) false x.Rn x.Rt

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
  show encode x &&& 0xBFFFFC00#32 = 0x88DFFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x88DFFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨18, by change 18 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 566) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0x88DFFC00#32 none 566 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 566 arm pinned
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
  change (if _ then _ else decode_ldar_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x) 0
      5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldar_aarch64_instrs_memory_ordered body dsz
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
    exact orderedLoad_run 32 32 (by decide) (by decide) (by decide) false x.Rn x.Rt 0 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact orderedLoad_run 64 64 (by decide) (by decide) (by decide) false x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAR

namespace LDARB

abbrev form : Form := .«ldarb_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 145407#22 +++ x.Rn +++ x.Rt

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 8 false .MemOp_LOAD x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg 8 32 false x.Rn x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x08DFFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x08DFFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨19, by change 19 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 567) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x08DFFC00#32 none 567 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 567 arm pinned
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
  change (if _ then _ else decode_ldarb_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldarb_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedLoad_run 8 32 (by decide) (by decide) (by decide) false x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDARB

namespace LDARH


abbrev form : Form := .«ldarh_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1193983#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x48DFFC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 16 false .MemOp_LOAD x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg 16 32 false x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x48DFFC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨20, by change 20 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 568) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x48DFFC00#32 none 568 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 568 arm pinned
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
  change (if _ then _ else decode_ldarh_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldarh_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedLoad_run 16 32 (by decide) (by decide) (by decide) false x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDARH

namespace LDLAR


abbrev form : Form := .«ldlar_aarch64_instrs_memory_ordered»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 145375#20 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xBFFFFC00#32 = 0x88DF7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered (dsz x) true .MemOp_LOAD x.Rn.toNat 0 (dsz x) false
      x.Rt.toNat (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg (dsz x) (dsz x) true x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x88DF7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨21, by change 21 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 569) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0x88DF7C00#32 none 569 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 569 arm pinned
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
  change (if _ then _ else decode_ldlar_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldlar_aarch64_instrs_memory_ordered body dsz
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
    exact orderedLoad_run 32 32 (by decide) (by decide) (by decide) true x.Rn x.Rt 0 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact orderedLoad_run 64 64 (by decide) (by decide) (by decide) true x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDLAR

namespace LDLARB


abbrev form : Form := .«ldlarb_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 145375#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x08DF7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 8 true .MemOp_LOAD x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg 8 32 true x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x08DF7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨22, by change 22 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 570) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x08DF7C00#32 none 570 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 570 arm pinned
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
  change (if _ then _ else decode_ldlarb_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldlarb_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedLoad_run 8 32 (by decide) (by decide) (by decide) true x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDLARB

namespace LDLARH


abbrev form : Form := .«ldlarh_aarch64_instrs_memory_ordered»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1193951#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x48DF7C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered 16 true .MemOp_LOAD x.Rn.toNat 0 32 false x.Rt.toNat
      (x.Rn.toNat != 31) false

def prog (x : Fields) : Prog := orderedLoadProg 16 32 true x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x48DF7C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨23, by change 23 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 571) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x48DF7C00#32 none 571 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 571 arm pinned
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
  change (if _ then _ else decode_ldlarh_aarch64_instrs_memory_ordered (Sail.BitVec.slice (encode x)
      0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0, h_Rs,
      h_L, h_size, hb10, hb11, hb12, hb13, hb14, hb16, hb17, hb18, hb19, hb20, BitVec.reduceBEq,
      bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldlarh_aarch64_instrs_memory_ordered body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact orderedLoad_run 16 32 (by decide) (by decide) (by decide) true x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDLARH

namespace LDAPR


abbrev form : Form := .«ldapr_aarch64_instrs_memory_ordered_rcpc»

structure Fields where
  sf : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 929776#20 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xBFFFFC00#32 = 0xB8BFC000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered_rcpc (dsz x) x.Rn.toNat 0 (dsz x) x.Rt.toNat (x.Rn.toNat !=
      31) false false

def prog (x : Fields) : Prog := rcpcLoadProg (dsz x) (dsz x) x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xBFFFFC00#32 = 0xB8BFC000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨3, by change 3 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 551) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0xB8BFC000#32 none 551 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 551 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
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
  change (if _ then _ else decode_ldapr_aarch64_instrs_memory_ordered_rcpc (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rs, h_size, hb16,
      hb17, hb18, hb19, hb20, BitVec.reduceBEq, bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldapr_aarch64_instrs_memory_ordered_rcpc body dsz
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
    exact rcpcLoad_run 32 32 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [body, prog, dsz, h1, ↓reduceIte]
    exact rcpcLoad_run 64 64 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAPR

namespace LDAPRB


abbrev form : Form := .«ldaprb_aarch64_instrs_memory_ordered_rcpc»

structure Fields where
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 929776#22 +++ x.Rn +++ x.Rt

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
  show encode x &&& 0xFFFFFC00#32 = 0x38BFC000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_ordered_rcpc 8 x.Rn.toNat 0 32 x.Rt.toNat (x.Rn.toNat != 31) false
      false

def prog (x : Fields) : Prog := rcpcLoadProg 8 32 x.Rn x.Rt

private theorem decode_eq : DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& 0xFFFFFC00#32 = 0x38BFC000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 9; decide
  let arm := List.get segments[3] ⟨5, by change 5 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 553) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xFFFFFC00#32 0x38BFC000#32 none 553 = true := by
    decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 553 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate
        winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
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
  change (if _ then _ else decode_ldaprb_aarch64_instrs_memory_ordered_rcpc (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5)
      (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rs, h_size, hb16,
      hb17, hb18, hb19, hb20, BitVec.reduceBEq, bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold decode_ldaprb_aarch64_instrs_memory_ordered_rcpc body
  have h31 := int_bne31 x.Rn.toNat
  simp only [h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]; rfl

private theorem exec_eq : ExecEqM body prog := by
  intro x s hm
  exact rcpcLoad_run 8 32 (by decide) (by decide) (by decide) x.Rn x.Rt 0 s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (prog x)) [] :=
  bti_eod_run decode_eq exec_eq
end LDAPRB

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedA1
