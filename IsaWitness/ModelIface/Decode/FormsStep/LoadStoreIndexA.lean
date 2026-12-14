/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA

namespace LdrImmPost

abbrev form : Form := .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) true (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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

private theorem field_v (x : Fields) : (encode x).extractLsb' 30 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0xB8400400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 628
    (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8400400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨26, by change 26 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 628) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBFE00C00#32 0xB8400400#32 none 628 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 628 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 628 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v) s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:32921.113-32921.114" (execBody x)
          (bumpState 4467 (bumpState 4466 (bumpState 4465 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU
        true u hm

theorem decode_eq : EodDecodeEq form encode D [4465, 4466, 4467] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 628 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4465, 4466, 4467] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrImmPost

namespace LdrImmPre

abbrev form : Form := .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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

private theorem field_v (x : Fields) : (encode x).extractLsb' 30 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0xB8400C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 629
    (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8400C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨27, by change 27 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 629) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBFE00C00#32 0xB8400C00#32 none 629 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 629 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 629 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v) s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33007.113-33007.114" (execBody x)
          (bumpState 4470 (bumpState 4469 (bumpState 4468 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false wb wbU
        true u hm

theorem decode_eq : EodDecodeEq form encode D [4468, 4469, 4470] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 629 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4468, 4469, 4470] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrImmPre

namespace LdrbImmPost

abbrev form : Form := .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) true (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE00C00#32 = 0x38400400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 631
    (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b01#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38400400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨29, by change 29 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 631) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0x38400400#32 none 631 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 631 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 631 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b01#2 0b00#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33179.113-33179.114" (execBody x)
          (bumpState 4476 (bumpState 4475 (bumpState 4474 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU
      true u hm

theorem decode_eq : EodDecodeEq form encode D [4474, 4475, 4476] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 631 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4474, 4475, 4476] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrbImmPost

namespace LdrbImmPre

abbrev form : Form := .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE00C00#32 = 0x38400C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 632
    (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b01#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38400C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨30, by change 30 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 632) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0x38400C00#32 none 632 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 632 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 632 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b01#2 0b00#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33265.113-33265.114" (execBody x)
          (bumpState 4479 (bumpState 4478 (bumpState 4477 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false wb wbU
      true u hm

theorem decode_eq : EodDecodeEq form encode D [4477, 4478, 4479] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 632 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4477, 4478, 4479] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrbImmPre

namespace LdrhImmPost

abbrev form : Form := .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) true (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE00C00#32 = 0x78400400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 634
    (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b01#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78400400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨32, by change 32 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 634) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0x78400400#32 none 634 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 634 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 634 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b01#2 0b01#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33437.113-33437.114" (execBody x)
          (bumpState 4485 (bumpState 4484 (bumpState 4483 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU
      true u hm

theorem decode_eq : EodDecodeEq form encode D [4483, 4484, 4485] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 634 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4483, 4484, 4485] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrhImmPost

namespace LdrhImmPre

abbrev form : Form := .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFE00C00#32 = 0x78400C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 635
    (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b01#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78400C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨33, by change 33 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 635) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0x78400C00#32 none 635 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 635 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 635 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b01#2 0b01#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33523.113-33523.114" (execBody x)
          (bumpState 4488 (bumpState 4487 (bumpState 4486 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact loadW_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false wb wbU
      true u hm

theorem decode_eq : EodDecodeEq form encode D [4486, 4487, 4488] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 635 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4486, 4487, 4488] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrhImmPre

namespace LdrsbImmPost

abbrev form : Form := .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) true (regsz x) false true x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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

private theorem field_v (x : Fields) : (encode x).extractLsb' 22 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x38800400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 637
    (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x38800400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨35, by change 35 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 637) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFA00C00#32 0x38800400#32 none 637 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 637 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 637 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b00#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33695.113-33695.114" (execBody x)
          (bumpState 4494 (bumpState 4493 (bumpState 4492 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadW_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU
        true u hm

theorem decode_eq : EodDecodeEq form encode D [4492, 4493, 4494] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 637 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4492, 4493, 4494] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrsbImmPost

namespace LdrsbImmPre

abbrev form : Form := .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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

private theorem field_v (x : Fields) : (encode x).extractLsb' 22 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x38800C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 638
    (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x38800C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨36, by change 36 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 638) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFA00C00#32 0x38800C00#32 none 638 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 638 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 638 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b00#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33781.113-33781.114" (execBody x)
          (bumpState 4497 (bumpState 4496 (bumpState 4495 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU true).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadW_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false wb wbU
        true u hm

theorem decode_eq : EodDecodeEq form encode D [4495, 4496, 4497] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 638 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4495, 4496, 4497] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrsbImmPre

namespace LdrshImmPost

abbrev form : Form := .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) true (regsz x) false true x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm9 (x : Fields) : (encode x).extractLsb' 12 9 = x.imm9 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 9 (rcases i with _ | i; · simp (config := {decide := true}))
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

private theorem field_v (x : Fields) : (encode x).extractLsb' 22 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x78800400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 640
    (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x78800400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨38, by change 38 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 640) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFA00C00#32 0x78800400#32 none 640 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 640 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 640 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b01#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:33953.113-33953.114" (execBody x)
          (bumpState 4503 (bumpState 4502 (bumpState 4501 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadW_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU
        true u hm

theorem decode_eq : EodDecodeEq form encode D [4501, 4502, 4503] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 640 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4501, 4502, 4503] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrshImmPost

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexA
