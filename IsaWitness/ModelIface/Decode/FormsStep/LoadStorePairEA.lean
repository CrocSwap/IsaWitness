/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit
open IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA

variable
  [IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

namespace LDXP

abbrev form : Form := .«ldxp_aarch64_instrs_memory_exclusive_pair»

structure Fields where
  sz : BitVec 1
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 4350#15 +++ x.Rt2 +++ x.Rn +++ x.Rt

def elsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclLoadPairCUProg bti false (elsz x) x.Rn x.Rt x.Rt2



private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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
  show encode x &&& 0xBFFF8000#32 = 0x887F0000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFFF8000#32 = 0x887F0000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨4, by change 4 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 580) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFFF8000#32 0x887F0000#32 none 580 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 580 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldxp_aarch64_instrs_memory_exclusive_pair (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 1)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rt2, h_o0,
      h_Rs, h_L, field_sz, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldxp_aarch64_instrs_memory_exclusive_pair _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have htt2 : ((x.Rt.toNat : Int) == (x.Rt2.toNat : Int)) = (x.Rt.toNat == x.Rt2.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hld_op : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  have hst_op : (MemOp.MemOp_LOAD == MemOp.MemOp_STORE) = false := by decide
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsh : Int.shiftl 32 (0#1 : BitVec 1).toNat = 32 := rfl
    have hm64 : (32 : Int) *i 2 = 64 := rfl
    have h32ne : ((32 : Int) == 64) = false := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 32 * 2 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    have h31nat : Sail.Int.toNatChecked ((31#5 : BitVec 5).toNat : Int) = (31#5 : BitVec 5).toNat :=
        rfl
    simp only [decode_ldxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h0, hsh, hm64, h32ne,
        h64nat, h32nat, h31nat, h31, htt2,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hld_op, hst_op, Bool.true_and, Bool.and_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclLoadPairCU_run b false 32 (by decide) x.Rn 31#5 x.Rt x.Rt2 _ st hmr hb
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsh : Int.shiftl 32 (1#1 : BitVec 1).toNat = 64 := rfl
    have hm128 : (64 : Int) *i 2 = 128 := rfl
    have h64eq : ((64 : Int) == 64) = true := rfl
    have h128nat : Sail.Int.toNatChecked (128 : Int) = 64 * 2 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    have h31nat : Sail.Int.toNatChecked ((31#5 : BitVec 5).toNat : Int) = (31#5 : BitVec 5).toNat :=
        rfl
    simp only [decode_ldxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h1, hsh, hm128, h64eq,
        h128nat, h64nat, h31nat, h31, htt2,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hld_op, hst_op, Bool.true_and, Bool.and_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclLoadPairCU_run b false 64 (by decide) x.Rn 31#5 x.Rt x.Rt2 _ st hmr hb
end LDXP

namespace LDAXP

abbrev form : Form := .«ldaxp_aarch64_instrs_memory_exclusive_pair»

structure Fields where
  sz : BitVec 1
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 4351#15 +++ x.Rt2 +++ x.Rn +++ x.Rt

def elsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclLoadPairCUProg bti true (elsz x) x.Rn x.Rt x.Rt2



private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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
  show encode x &&& 0xBFFF8000#32 = 0x887F8000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFFF8000#32 = 0x887F8000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨3, by change 3 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 579) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFFF8000#32 0x887F8000#32 none 579 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 579 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_Rs : (encode x).extractLsb' 16 5 = 31#5 := sliceOfMask (lo := 16) (len := 5) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 1#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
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
  change (if _ then _ else decode_ldaxp_aarch64_instrs_memory_exclusive_pair (Sail.BitVec.slice
      (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5)
      (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice
      (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 1)) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rt2, h_o0,
      h_Rs, h_L, field_sz, hb16, hb17, hb18, hb19, hb20,
    BitVec.reduceBEq, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldaxp_aarch64_instrs_memory_exclusive_pair _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have htt2 : ((x.Rt.toNat : Int) == (x.Rt2.toNat : Int)) = (x.Rt.toNat == x.Rt2.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hld_op : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  have hst_op : (MemOp.MemOp_LOAD == MemOp.MemOp_STORE) = false := by decide
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsh : Int.shiftl 32 (0#1 : BitVec 1).toNat = 32 := rfl
    have hm64 : (32 : Int) *i 2 = 64 := rfl
    have h32ne : ((32 : Int) == 64) = false := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 32 * 2 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    have h31nat : Sail.Int.toNatChecked ((31#5 : BitVec 5).toNat : Int) = (31#5 : BitVec 5).toNat :=
        rfl
    simp only [decode_ldaxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h0, hsh, hm64, h32ne,
        h64nat, h32nat, h31nat, h31, htt2,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hld_op, hst_op, Bool.true_and, Bool.and_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclLoadPairCU_run b true 32 (by decide) x.Rn 31#5 x.Rt x.Rt2 _ st hmr hb
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsh : Int.shiftl 32 (1#1 : BitVec 1).toNat = 64 := rfl
    have hm128 : (64 : Int) *i 2 = 128 := rfl
    have h64eq : ((64 : Int) == 64) = true := rfl
    have h128nat : Sail.Int.toNatChecked (128 : Int) = 64 * 2 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    have h31nat : Sail.Int.toNatChecked ((31#5 : BitVec 5).toNat : Int) = (31#5 : BitVec 5).toNat :=
        rfl
    simp only [decode_ldaxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h1, hsh, hm128, h64eq,
        h128nat, h64nat, h31nat, h31, htt2,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, hld_op, hst_op, Bool.true_and, Bool.and_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclLoadPairCU_run b true 64 (by decide) x.Rn 31#5 x.Rt x.Rt2 _ st hmr hb
end LDAXP

namespace STXP

abbrev form : Form := .«stxp_aarch64_instrs_memory_exclusive_pair»

structure Fields where
  sz : BitVec 1
  Rs : BitVec 5
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 65#9 +++ x.Rs +++ 0#1 +++ x.Rt2 +++ x.Rn +++
    x.Rt

private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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
  show encode x &&& 0xBFE08000#32 = 0x88200000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def elsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclStorePairCUProg bti false (elsz x) x.Rn x.Rs x.Rt
    x.Rt2

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFE08000#32 = 0x88200000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨6, by change 6 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 582) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFE08000#32 0x88200000#32 none 582 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 582 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_o0 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  change decode_stxp_aarch64_instrs_memory_exclusive_pair (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 1) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rt2, h_o0,
      field_Rs, h_L, field_sz]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stxp_aarch64_instrs_memory_exclusive_pair _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hst2 : ((x.Rs.toNat : Int) == (x.Rt2.toNat : Int)) = (x.Rs.toNat == x.Rt2.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsh : Int.shiftl 32 (0#1 : BitVec 1).toNat = 32 := rfl
    have hm64 : (32 : Int) *i 2 = 64 := rfl
    have h32ne : ((32 : Int) == 64) = false := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 32 * 2 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    simp only [decode_stxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h0, hsh, hm64, h32ne,
        h64nat, h32nat, h31, hst, hst2, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStorePairCU_run b false 32 (by decide) x.Rn x.Rs x.Rt x.Rt2 _ _ st hmr hb
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsh : Int.shiftl 32 (1#1 : BitVec 1).toNat = 64 := rfl
    have hm128 : (64 : Int) *i 2 = 128 := rfl
    have h64eq : ((64 : Int) == 64) = true := rfl
    have h128nat : Sail.Int.toNatChecked (128 : Int) = 64 * 2 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    simp only [decode_stxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h1, hsh, hm128, h64eq,
        h128nat, h64nat, h31, hst, hst2, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStorePairCU_run b false 64 (by decide) x.Rn x.Rs x.Rt x.Rt2 _ _ st hmr hb
end STXP

namespace STLXP

abbrev form : Form := .«stlxp_aarch64_instrs_memory_exclusive_pair»

structure Fields where
  sz : BitVec 1
  Rs : BitVec 5
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 65#9 +++ x.Rs +++ 1#1 +++ x.Rt2 +++ x.Rn +++
    x.Rt

private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rs (x : Fields) : (encode x).extractLsb' 16 5 = x.Rs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 10 5 = x.Rt2 := by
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
  show encode x &&& 0xBFE08000#32 = 0x88208000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def elsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32

def prog (bti : Bool) (x : Fields) : Prog := exclStorePairCUProg bti true (elsz x) x.Rn x.Rs x.Rt
    x.Rt2

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFE08000#32 = 0x88208000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨5, by change 5 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 581) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFE08000#32 0x88208000#32 none 581 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 581 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_o0 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_L : (encode x).extractLsb' 22 1 = 0#1 := sliceOfMask (lo := 22) (len := 1) pinned (by
      decide)
  change decode_stlxp_aarch64_instrs_memory_exclusive_pair (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 5) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 30 1) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rt2, h_o0,
      field_Rs, h_L, field_sz]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stlxp_aarch64_instrs_memory_exclusive_pair _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hst : ((x.Rs.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rs.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hst2 : ((x.Rs.toNat : Int) == (x.Rt2.toNat : Int)) = (x.Rs.toNat == x.Rt2.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hsn : ((x.Rs.toNat : Int) == (x.Rn.toNat : Int)) = (x.Rs.toNat == x.Rn.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hld_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsh : Int.shiftl 32 (0#1 : BitVec 1).toNat = 32 := rfl
    have hm64 : (32 : Int) *i 2 = 64 := rfl
    have h32ne : ((32 : Int) == 64) = false := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 32 * 2 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    simp only [decode_stlxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h0, hsh, hm64, h32ne,
        h64nat, h32nat, h31, hst, hst2, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStorePairCU_run b true 32 (by decide) x.Rn x.Rs x.Rt x.Rt2 _ _ st hmr hb
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsh : Int.shiftl 32 (1#1 : BitVec 1).toNat = 64 := rfl
    have hm128 : (64 : Int) *i 2 = 128 := rfl
    have h64eq : ((64 : Int) == 64) = true := rfl
    have h128nat : Sail.Int.toNatChecked (128 : Int) = 64 * 2 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    simp only [decode_stlxp_aarch64_instrs_memory_exclusive_pair, prog, elsz, h1, hsh, hm128, h64eq,
        h128nat, h64nat, h31, hst, hst2, hsn, Sail.Int.toNatChecked, Int.natCast_nonneg,
        Int.toNat_natCast,
      BitVec.reduceBEq, hst_op, hld_op, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    exact exclStorePairCU_run b true 64 (by decide) x.Rn x.Rs x.Rt x.Rt2 _ _ st hmr hb
end STLXP

namespace LDCLRP

abbrev form : Form := .«ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 25#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rt2 +++ 4#6 +++ x.Rn +++
    x.Rt

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 16 5 = x.Rt2 := by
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
  show encode x &&& 0xFF20FC00#32 = 0x19201000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog :=
  lse128DecodeProg bti x.Rt x.Rt2 (some 4438)
    (atomic128Prog 4437 Lse128Op.clr (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2)

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFF20FC00#32 = 0x19201000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨19, by change 19 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 595) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xFF20FC00#32 0x19201000#32 none 595 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 595 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_opc : (encode x).extractLsb' 12 3 = 1#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  have h_o3 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_S : (encode x).extractLsb' 30 1 = 0#1 := sliceOfMask (lo := 30) (len := 1) pinned (by
      decide)
  change decode_ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp (Sail.BitVec.slice (encode x) 0
      5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 1) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, h_o3,
      field_Rt2, field_R, field_A, h_S]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp _ _ _ _ _ _ _ _ st = (prog b
      x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decode_ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, prog, h31,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact lse128Decode_run_draw b x.Rt x.Rt2 4438 _ _ _ st hb hmr.nRW hmr.aa64el0
    ⟨_, rfl⟩ (ldclrp_run (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2 (bumpState 4438 st)
      (memReady_regs (s := st) rfl hmr))
end LDCLRP

namespace LDSETP

abbrev form : Form := .«ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 25#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rt2 +++ 12#6 +++ x.Rn +++
    x.Rt

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 16 5 = x.Rt2 := by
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
  show encode x &&& 0xFF20FC00#32 = 0x19203000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog :=
  lse128DecodeProg bti x.Rt x.Rt2 (some 4582)
    (atomic128Prog 4581 Lse128Op.set (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2)

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFF20FC00#32 = 0x19203000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by change 6 < 9; decide
  let arm := List.get segments[6] ⟨20, by change 20 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 668) = some arm := rfl
  have certificate : certifiedSegment catalog 6 0xFF20FC00#32 0x19203000#32 none 668 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 668 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_opc : (encode x).extractLsb' 12 3 = 3#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  have h_o3 : (encode x).extractLsb' 15 1 = 0#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_S : (encode x).extractLsb' 30 1 = 0#1 := sliceOfMask (lo := 30) (len := 1) pinned (by
      decide)
  change decode_ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp (Sail.BitVec.slice (encode x) 0
      5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 1) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, h_o3,
      field_Rt2, field_R, field_A, h_S]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp _ _ _ _ _ _ _ _ st = (prog b
      x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decode_ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, prog, h31,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact lse128Decode_run_draw b x.Rt x.Rt2 4582 _ _ _ st hb hmr.nRW hmr.aa64el0
    ⟨_, rfl⟩ (ldsetp_run (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2 (bumpState 4582 st)
      (memReady_regs (s := st) rfl hmr))
end LDSETP

namespace SWPP

abbrev form : Form := .«swpp_aarch64_instrs_memory_atomicops_swp_128»

structure Fields where
  A : BitVec 1
  R : BitVec 1
  Rt2 : BitVec 5
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 25#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rt2 +++ 32#6 +++ x.Rn +++
    x.Rt

private theorem field_A (x : Fields) : (encode x).extractLsb' 23 1 = x.A := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : (encode x).extractLsb' 22 1 = x.R := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt2 (x : Fields) : (encode x).extractLsb' 16 5 = x.Rt2 := by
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
  show encode x &&& 0xFF20FC00#32 = 0x19208000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def prog (bti : Bool) (x : Fields) : Prog :=
  lse128DecodeProg bti x.Rt x.Rt2 none
    (atomic128Prog 5018 Lse128Op.swp (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2)

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xFF20FC00#32 = 0x19208000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 8 < segments.length := by change 8 < 9; decide
  let arm := List.get segments[8] ⟨10, by change 10 < 11; decide⟩
  have winner : segments[8].find? (fun entry => entry.route.see == 1003) = some arm := rfl
  have certificate : certifiedSegment catalog 8 0xFF20FC00#32 0x19208000#32 none 1003 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 8 segmentIndex none 1003 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_opc : (encode x).extractLsb' 12 3 = 0#3 := sliceOfMask (lo := 12) (len := 3) pinned (by
      decide)
  have h_o3 : (encode x).extractLsb' 15 1 = 1#1 := sliceOfMask (lo := 15) (len := 1) pinned (by
      decide)
  have h_S : (encode x).extractLsb' 30 1 = 0#1 := sliceOfMask (lo := 30) (len := 1) pinned (by
      decide)
  change decode_swpp_aarch64_instrs_memory_atomicops_swp_128 (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice
      (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1)
      (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 1) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, h_o3,
      field_Rt2, field_R, field_A, h_S]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_swpp_aarch64_instrs_memory_atomicops_swp_128 _ _ _ _ _ _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [decode_swpp_aarch64_instrs_memory_atomicops_swp_128, prog, h31, Sail.Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact lse128Decode_run_nodraw b x.Rt x.Rt2 _ _ st hb hmr.nRW hmr.aa64el0
    (swpp_run (x.A == 1#1) (x.R == 1#1) x.Rn x.Rt x.Rt2 st hmr)
end SWPP

end IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEA
