/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWBKit
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWB

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

namespace LDAPR_WB

abbrev form : Form := .«ldapr_aarch64_instrs_memory_ordered_rcpc_writeback»

structure Fields where
  sz : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 421890#20 +++ x.Rn +++ x.Rt

private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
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
  show encode x &&& 0xBFFFFC00#32 = 0x99C00800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32
def off (x : Fields) : Nat := if x.sz = 1#1 then 8 else 4

def prog (bti : Bool) (x : Fields) : Prog :=
  wbOverlapLD bti ((x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)) fun wb wbU =>
    rcpcLoadWBProg (dsz x) (dsz x) (off x) x.Rn x.Rt wb wbU

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x99C00800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 3 < segments.length := by change 3 < 9; decide
  let arm := List.get segments[3] ⟨4, by change 4 < 28; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 552) = some arm := rfl
  have certificate : certifiedSegment catalog 3 0xBFFFFC00#32 0x99C00800#32 none 552 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 552 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sz := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback (Sail.BitVec.slice (encode x) 0
      5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hnt : ((x.Rn.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rn.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsz2 : (1#1 : BitVec 1) +++ 0#1 = 2#2 := rfl
    have hdsz : Int.shiftl 8 (2#2 : BitVec 2).toNat = 32 := rfl
    have hoff : Int.shiftl 1 (2#2 : BitVec 2).toNat = 4 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    have h4nat : Sail.Int.toNatChecked (4 : Int) = 4 := rfl
    have hnn : Sail.Int.toNatChecked (x.Rn.toNat : Int) = x.Rn.toNat := by simp
        [Sail.Int.toNatChecked]
    have htn : Sail.Int.toNatChecked (x.Rt.toNat : Int) = x.Rt.toNat := by simp
        [Sail.Int.toNatChecked]
    simp only [decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, prog, dsz, off, h0, hsz2,
        hdsz, hoff, h32nat, h4nat, hnn, htn, h31, hnt,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeLD2_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun wb wbU u hu =>
      rcpcLoadWB_run 32 32 4 (by decide) (by decide) (by decide) x.Rn x.Rt wb wbU u (memReady_regs
          hu hmr)
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsz3 : (1#1 : BitVec 1) +++ 1#1 = 3#2 := rfl
    have hdsz : Int.shiftl 8 (3#2 : BitVec 2).toNat = 64 := rfl
    have hoff : Int.shiftl 1 (3#2 : BitVec 2).toNat = 8 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    have h8nat : Sail.Int.toNatChecked (8 : Int) = 8 := rfl
    have hnn : Sail.Int.toNatChecked (x.Rn.toNat : Int) = x.Rn.toNat := by simp
        [Sail.Int.toNatChecked]
    have htn : Sail.Int.toNatChecked (x.Rt.toNat : Int) = x.Rt.toNat := by simp
        [Sail.Int.toNatChecked]
    simp only [decode_ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, prog, dsz, off, h1, hsz3,
        hdsz, hoff, h64nat, h8nat, hnn, htn, h31, hnt,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeLD2_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun wb wbU u hu =>
      rcpcLoadWB_run 64 64 8 (by decide) (by decide) (by decide) x.Rn x.Rt wb wbU u (memReady_regs
          hu hmr)
end LDAPR_WB

namespace STLR_WB

abbrev form : Form := .«stlr_aarch64_instrs_memory_ordered_writeback»

structure Fields where
  sz : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 1#1 +++ x.sz +++ 417794#20 +++ x.Rn +++ x.Rt

private theorem field_sz (x : Fields) : (encode x).extractLsb' 30 1 = x.sz := by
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
  show encode x &&& 0xBFFFFC00#32 = 0x99800800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

def dsz (x : Fields) : Nat := if x.sz = 1#1 then 64 else 32
def off (x : Fields) : Int := if x.sz = 1#1 then -8 else -4

def prog (bti : Bool) (x : Fields) : Prog :=
  wbOverlapST bti ((x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)) fun rtU =>
    orderedStoreWBProg (dsz x) (off x) x.Rn x.Rt rtU

theorem decode_eq : EodDecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& 0xBFFFFC00#32 = 0x99800800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 4 < segments.length := by change 4 < 9; decide
  let arm := List.get segments[4] ⟨0, by change 0 < 26; decide⟩
  have winner : segments[4].find? (fun entry => entry.route.see == 576) = some arm := rfl
  have certificate : certifiedSegment catalog 4 0xBFFFFC00#32 0x99800800#32 none 576 = true := by
      decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s 4 segmentIndex none 576 arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (ready_see form s
        ready)) certificate winner
  rw [exactCall]
  have h_size : (encode x).extractLsb' 30 2 = 1#1 +++ x.sz := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  change decode_stlr_aarch64_instrs_memory_ordered_writeback (Sail.BitVec.slice (encode x) 0 5)
      (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp (config := {decide := true}) only [Sail.BitVec.slice, field_Rt, field_Rn, h_size]
  let st := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_stlr_aarch64_instrs_memory_ordered_writeback _ _ _ st = (prog b x).run st
  have h31 := int_bne31 x.Rn.toNat
  have hnt : ((x.Rn.toNat : Int) == (x.Rt.toNat : Int)) = (x.Rn.toNat == x.Rt.toNat) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]; omega)
  have hmr : MemReady st := memReady_decode form.seeIndex [] (memReady_of ready)
  rcases hsz : x.sz.toNat with _ | _
  · have h0 : x.sz = 0#1 := by bv_omega
    have hsz2 : (1#1 : BitVec 1) +++ 0#1 = 2#2 := rfl
    have hdsz : Int.shiftl 8 (2#2 : BitVec 2).toNat = 32 := rfl
    have hoff : (Neg.neg 1 : Int) *i (Int.shiftl 1 (2#2 : BitVec 2).toNat) = -4 := rfl
    have h32nat : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
    simp only [decode_stlr_aarch64_instrs_memory_ordered_writeback, prog, dsz, off, h0, hsz2, hdsz,
        hoff, h32nat, h31, hnt,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeST_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun rtU u hu =>
      orderedStoreWB_run 32 32 (-4) (by decide) x.Rn x.Rt rtU u (memReady_regs hu hmr)
  · have h1 : x.sz = 1#1 := by bv_omega
    have hsz3 : (1#1 : BitVec 1) +++ 1#1 = 3#2 := rfl
    have hdsz : Int.shiftl 8 (3#2 : BitVec 2).toNat = 64 := rfl
    have hoff : (Neg.neg 1 : Int) *i (Int.shiftl 1 (3#2 : BitVec 2).toNat) = -8 := rfl
    have h64nat : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
    simp only [decode_stlr_aarch64_instrs_memory_ordered_writeback, prog, dsz, off, h1, hsz3, hdsz,
        hoff, h64nat, h31, hnt,
      Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
      BitVec.reduceBEq, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    exact wbDecodeST_run b _ _ _ _ st hb hmr.nRW hmr.aa64el0 fun rtU u hu =>
      orderedStoreWB_run 64 64 (-8) (by decide) x.Rn x.Rt rtU u (memReady_regs hu hmr)
end STLR_WB

namespace Ldra

abbrev form : Form := .«ldra_aarch64_instrs_memory_single_general_immediate_signed_pac»

structure Fields where
  M : BitVec 1
  S : BitVec 1
  imm9 : BitVec 9
  W : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0xF8#8 +++ x.M +++ x.S +++ 1#1 +++ x.imm9 +++ x.W +++ 1#1 +++ x.Rn +++ x.Rt

def offset (x : Fields) : BitVec 64 := (sign_extend (x.S +++ x.imm9) 64) <<< (3 : Nat)
def keyA (x : Fields) : Bool := x.M == 0#1
def wb (x : Fields) : Bool := x.W == 1#1
def tc (x : Fields) : Bool := x.W == 1#1 || ((x.Rn.toNat : Int) != 31)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_pac .MemOp_LOAD x.Rn.toNat false
      (offset x)
    x.Rt.toNat (tc x) (keyA x) (wb x)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_PAuth)
    (EodCases.eodW b (ldraProg x.Rn x.Rt (offset x) (keyA x) (wb x) (tc x))) (EodCases.eodW b undef)



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_M (x : Fields) : (encode x).extractLsb' 23 1 = x.M := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_S (x : Fields) : (encode x).extractLsb' 22 1 = x.S := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_W (x : Fields) : (encode x).extractLsb' 11 1 = x.W := by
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
  show encode x &&& 0xFF200400#32 = 0xF8200400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 667
    (decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9 x.S
        x.M 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF200400#32 = 0xF8200400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨19, by change 19 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 667) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFF200400#32 0xF8200400#32 none 667 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 667 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 11 1)
    (Sail.BitVec.slice (encode x) 12 9) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice
        (encode x) 23 1)
    (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 667 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_W, field_imm9, field_S, field_M,
      field_size]

private theorem decodeBody (x : Fields) (t : State) :
    decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9 x.S
        x.M 0b11#2 t =
      if featureAt t.regs .FEAT_PAuth = true then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) t
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => (sailThrow (.Error_Undefined ()) : SailM
          Unit)) t := by
  unfold decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac
  cases hf : featureAt t.regs .FEAT_PAuth <;>
    simp (config := {decide := true}) only [HavePACExt, feature_run, hf, bind, EStateM.bind, pure,
        EStateM.pure,
      execBody, offset, keyA, wb, tc, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
          ↓reduceIte,
      Int.toNat_natCast, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or,
          Bool.false_or,
      Bool.or_false, Bool.or_true, bne_self_eq_false] <;> rfl

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready)]
  have hm0 := memReady_decode form.seeIndex [] (memReady_of ready)
  let t : State := { s with regs := Register.SEE.set 667 s.regs }
  have hm : MemReady t := hm0
  simp only [decodePrefix, run_setRegs, run_bumps, D, run_test]
  change _ = if featureAt t.regs .FEAT_PAuth = true then
    (EodCases.eodW b (ldraProg x.Rn x.Rt (offset x) (keyA x) (wb x) (tc x))).run t else
        (EodCases.eodW b undef).run t
  change decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac x.Rt x.Rn x.W x.imm9
      x.S x.M 0b11#2
    t = _
  rw [decodeBody]
  cases featureAt t.regs .FEAT_PAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact eod_bind b _ undef _ hb hm.nRW hm.aa64el0 rfl
  · simp only [↓reduceIte]
    exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0
      (ldra_run x.Rn x.Rt (offset x) (keyA x) (wb x) (tc x) _ hm)
end Ldra

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedWB
