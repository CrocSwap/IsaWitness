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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2

namespace STXR

abbrev form : Form := .«stxr_aarch64_instrs_memory_exclusive_single»

structure Fields where
  sf : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 64#9 +++ x.Rs +++ 31#6 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti false (dsz x) x.Rn x.Rs x.Rt



private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFE0FC00#32 = 0x88007C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFE0FC00#32 = 0x88007C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨16, by change 16 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 592) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFE0FC00#32 0x88007C00#32 none 592 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 592 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stxr_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stxr_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [decode_stxr_aarch64_instrs_memory_exclusive_single, prog, dsz, h0, h31, hst, hsn,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b false 32 32 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [decode_stxr_aarch64_instrs_memory_exclusive_single, prog, dsz, h1, h31, hst, hsn,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b false 64 64 64 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STXR

namespace STXRB


abbrev form : Form := .«stxrb_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 64#11 +++ x.Rs +++ 31#6 +++ x.Rn +++ x.Rt

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE0FC00#32 = 0x08007C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti false 8 x.Rn x.Rs x.Rt

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x08007C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨17, by change 17 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 593) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFE0FC00#32 0x08007C00#32 none 593 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 593 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stxrb_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stxrb_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [decode_stxrb_aarch64_instrs_memory_exclusive_single, prog, h31, hst, hsn,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact exclStoreCU_run b false 8 8 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STXRB

namespace STXRH


abbrev form : Form := .«stxrh_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 576#11 +++ x.Rs +++ 31#6 +++ x.Rn +++ x.Rt

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE0FC00#32 = 0x48007C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti false 16 x.Rn x.Rs x.Rt

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x48007C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨18, by change 18 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 594) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFE0FC00#32 0x48007C00#32 none 594 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 594 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stxrh_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stxrh_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [decode_stxrh_aarch64_instrs_memory_exclusive_single, prog, h31, hst, hsn,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact exclStoreCU_run b false 16 16 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STXRH

namespace STLXR

abbrev form : Form := .«stlxr_aarch64_instrs_memory_exclusive_single»

structure Fields where
  sf : BitVec 1
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sf +++ 64#9 +++ x.Rs +++ 63#6 +++ x.Rn +++ x.Rt

def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti true (dsz x) x.Rn x.Rs x.Rt



private theorem field_sf (x : Fields) : (encode x).extractLsb' 30 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFE0FC00#32 = 0x8800FC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFE0FC00#32 = 0x8800FC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨13, by change 13 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 589) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFE0FC00#32 0x8800FC00#32 none 589 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 589 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stlxr_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stlxr_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [decode_stlxr_aarch64_instrs_memory_exclusive_single, prog, dsz, h0, h31, hst, hsn,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b true 32 32 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [decode_stlxr_aarch64_instrs_memory_exclusive_single, prog, dsz, h1, h31, hst, hsn,
        Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStoreCU_run b true 64 64 64 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STLXR

namespace STLXRB


abbrev form : Form := .«stlxrb_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 64#11 +++ x.Rs +++ 63#6 +++ x.Rn +++ x.Rt

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE0FC00#32 = 0x0800FC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti true 8 x.Rn x.Rs x.Rt

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x0800FC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨14, by change 14 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 590) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFE0FC00#32 0x0800FC00#32 none 590 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 590 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 0#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stlxrb_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stlxrb_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [decode_stlxrb_aarch64_instrs_memory_exclusive_single, prog, h31, hst, hsn,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact exclStoreCU_run b true 8 8 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STLXRB

namespace STLXRH


abbrev form : Form := .«stlxrh_aarch64_instrs_memory_exclusive_single»

structure Fields where
  Rs : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 576#11 +++ x.Rs +++ 63#6 +++ x.Rn +++ x.Rt

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE0FC00#32 = 0x4800FC00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog := exclStoreCUProg bti true 16 x.Rn x.Rs x.Rt

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x4800FC00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨15, by change 15 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 591) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFFE0FC00#32 0x4800FC00#32 none 591 = true := by
      decide
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 591 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#2 := sliceOfMask (lo := 30) (len := 2) pinned (by
      decide)
  have h_Rt2 : (encode x).extractLsb' 10 5 = 31#5 := sliceOfMask (lo := 10) (len := 5) pinned (by
      decide)
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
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
  change (if _ then _ else decode_stlxrh_aarch64_instrs_memory_exclusive_single (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_Rt2, h_o0,
      field_Rs, h_L, h_size, hb10, hb11, hb12, hb13, hb14,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stlxrh_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [decode_stlxrh_aarch64_instrs_memory_exclusive_single, prog, h31, hst, hsn,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    BitVec.reduceBEq, hst_op, hld_op, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact exclStoreCU_run b true 16 16 32 (by decide) x.Rn x.Rs x.Rt 31#5 _ _ st hb hmr
end STLXRH

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExcl2
