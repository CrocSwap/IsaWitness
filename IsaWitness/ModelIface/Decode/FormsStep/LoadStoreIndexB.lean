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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB

namespace LdrshImmPre

abbrev form : Form := .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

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
    (offset x) false (regsz x) false true x.Rt.toNat true wbU wb

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b (overlap x) fun wb wbU => loadProg 4463 4464
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU true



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
  show encode x &&& 0xFFA00C00#32 = 0x78800C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 641
    (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x78800C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨39, by change 39 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 641) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFA00C00#32 0x78800C00#32 none 641 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 641 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 641 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        (1#1 +++ x.v) 0b01#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:34039.113-34039.114" (execBody x)
          (bumpState 4506 (bumpState 4505 (bumpState 4504 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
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
        decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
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

theorem decode_eq : EodDecodeEq form encode D [4504, 4505, 4506] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 641 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4504, 4505, 4506] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrshImmPre

namespace LdrswImmPost

abbrev form : Form := .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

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



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b10#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0xB8800400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 643
    (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 0b10#2 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xB8800400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨41, by change 41 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 643) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0xB8800400#32 none 643 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 643 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 643 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b10#2 0b10#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:34211.113-34211.114" (execBody x)
          (bumpState 4512 (bumpState 4511 (bumpState 4510 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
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
        decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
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
  simp only [dsz, regsz]
  exact loadW_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) true wb wbU true
      u hm

theorem decode_eq : EodDecodeEq form encode D [4510, 4511, 4512] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 643 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4510, 4511, 4512] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrswImmPost

namespace LdrswImmPre

abbrev form : Form := .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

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



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b10#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0xB8800C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 644
    (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b10#2 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xB8800C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨42, by change 42 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 644) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFE00C00#32 0xB8800C00#32 none 644 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 644 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 644 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b10#2 0b10#2 s =
      wbDecodeLD c0 (overlap x) "sail-inputs/15-instrs64.sail:34297.113-34297.114" (execBody x)
          (bumpState 4515 (bumpState 4514 (bumpState 4513 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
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
        decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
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
  simp only [dsz, regsz]
  exact loadW_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false wb wbU
      true u hm

theorem decode_eq : EodDecodeEq form encode D [4513, 4514, 4515] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 644 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4513, 4514, 4515] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end LdrswImmPre

namespace StrImmPost

abbrev form : Form := .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) true (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) true true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xBFE00C00#32 = 0xB8000400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 646
    (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8000400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨44, by change 44 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 646) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBFE00C00#32 0xB8000400#32 none 646 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 646 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 646 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v) s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:34488.107-34488.108" (execBody x)
          (bumpState 4521 (bumpState 4520 (bumpState 4519 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (simp (config := {decide := true}) [
        decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (simp (config := {decide := true}) [
        decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) true true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4519, 4520, 4521] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4519, 4520, 4521] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrImmPost

namespace StrImmPre

abbrev form : Form := .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) false true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = (1#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xBFE00C00#32 = 0xB8000C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 647
    (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8000C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨45, by change 45 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 647) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBFE00C00#32 0xB8000C00#32 none 647 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 647 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 647 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v) s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:34574.107-34574.108" (execBody x)
          (bumpState 4524 (bumpState 4523 (bumpState 4522 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (simp (config := {decide := true}) [
        decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨v, imm9, Rn, Rt⟩
    rcases bit1_cases v with rfl | rfl <;>
    dsimp only at ho hq ⊢ <;>
    (simp (config := {decide := true}) [
        decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) false true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4522, 4523, 4524] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4522, 4523, 4524] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrImmPre

namespace StrbImmPost

abbrev form : Form := .«strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) true (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) true true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0x38000400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 649
    (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b00#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38000400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨1, by change 1 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 649) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38000400#32 none 649 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 649 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 649 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b00#2 0b00#2 s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:34746.107-34746.108" (execBody x)
          (bumpState 4530 (bumpState 4529 (bumpState 4528 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) true true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4528, 4529, 4530] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4528, 4529, 4530] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrbImmPost

namespace StrbImmPre

abbrev form : Form := .«strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) false true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b00#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0x38000C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 650
    (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b00#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38000C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨2, by change 2 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 650) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38000C00#32 none 650 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 650 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 650 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b00#2 0b00#2 s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:34832.107-34832.108" (execBody x)
          (bumpState 4533 (bumpState 4532 (bumpState 4531 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) false true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4531, 4532, 4533] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4531, 4532, 4533] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrbImmPre

namespace StrhImmPost

abbrev form : Form := .«strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b01#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) true (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) true true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0x78000400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 652
    (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b00#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78000400#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨4, by change 4 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 652) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78000400#32 none 652 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 652 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 652 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx x.Rt x.Rn x.imm9
        0b00#2 0b01#2 s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:35004.107-35004.108" (execBody x)
          (bumpState 4539 (bumpState 4538 (bumpState 4537 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) true true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4537, 4538, 4539] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4537, 4538, 4539] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrhImmPost

namespace StrhImmPre

abbrev form : Form := .«strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b11#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat true false true

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b (overlap x) fun rtU => storeProg 4463 4464
    (dsz x) x.Rn x.Rt (offset x) false true false rtU true



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b00#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0x78000C00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 653
    (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b00#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78000C00#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨5, by change 5 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 653) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78000C00#32 none 653 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 653 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 653 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx x.Rt x.Rn x.imm9
        0b00#2 0b01#2 s =
      wbDecodeST (overlap x) "sail-inputs/15-instrs64.sail:35090.107-35090.108" (execBody x)
          (bumpState 4542 (bumpState 4541 (bumpState 4540 s))) := by
  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with ⟨imm9, Rn, Rt⟩
    (simp (config := {decide := true}) [
        decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
            undefined_MemOp, wbDecodeLD, wbDecodeST,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) false true false rtU true u hm

theorem decode_eq : EodDecodeEq form encode D [4540, 4541, 4542] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4540, 4541, 4542] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end StrhImmPre

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreIndexB
