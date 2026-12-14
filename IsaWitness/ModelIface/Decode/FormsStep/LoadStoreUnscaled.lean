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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled

namespace Ldur

abbrev form : Form :=
    .«ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xBFE00C00#32 = 0xB8400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 680
    (decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨32, by change 32 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 680) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8400000#32 none 680 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 680 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 680 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v) s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37599.113-37599.114" (execBody x) (bumpState
          4618 (bumpState 4617 (bumpState 4616 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadN_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
        false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4616, 4617, 4618] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 680 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4616, 4617, 4618] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldur

namespace Ldurb

abbrev form : Form := .«ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xFFE00C00#32 = 0x38400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 681
    (decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨33, by change 33 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 681) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38400000#32 none 681 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 681 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 681 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 0b00#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37689.113-37689.114" (execBody x) (bumpState
          4621 (bumpState 4620 (bumpState 4619 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadN_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
      false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4619, 4620, 4621] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 681 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4619, 4620, 4621] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldurb

namespace Ldurh

abbrev form : Form := .«ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xFFE00C00#32 = 0x78400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 682
    (decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨34, by change 34 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 682) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78400000#32 none 682 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 682 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 682 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b01#2 0b01#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37779.113-37779.114" (execBody x) (bumpState
          4624 (bumpState 4623 (bumpState 4622 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadN_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
      false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4622, 4623, 4624] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 682 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4622, 4623, 4624] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldurh

namespace Ldursb

abbrev form : Form := .«ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) true x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xFFA00C00#32 = 0x38800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 683
    (decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x38800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨35, by change 35 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 683) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x38800000#32 none 683 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 683 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 683 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b00#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37869.113-37869.114" (execBody x) (bumpState
          4627 (bumpState 4626 (bumpState 4625 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadN_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
        false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4625, 4626, 4627] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 683 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4625, 4626, 4627] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldursb

namespace Ldursh

abbrev form : Form := .«ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) true x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xFFA00C00#32 = 0x78800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 684
    (decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x78800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨36, by change 36 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 684) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x78800000#32 none 684 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 684 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 684 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b01#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37959.113-37959.114" (execBody x) (bumpState
          4630 (bumpState 4629 (bumpState 4628 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadN_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
        false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4628, 4629, 4630] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 684 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4628, 4629, 4630] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldursh

namespace Ldursw

abbrev form : Form := .«ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => loadProg 4614 4615 (dsz x)
    (regsz x) true x.Rn x.Rt (offset x) false false false (tc x)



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
  show encode x &&& 0xFFE00C00#32 = 0xB8800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 685
    (decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b10#2 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xB8800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨37, by change 37 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 685) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0xB8800000#32 none 685 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 685 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 685 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b10#2 0b10#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:38049.113-38049.114" (execBody x) (bumpState
          4633 (bumpState 4632 (bumpState 4631 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl); all_goals exact
            .Constraint_NONE)

private theorem exec (x : Fields) (wb wbU : Bool) (u : State) (hm : MemReady u) : execBody x wb wbU
    u = (loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc
    x)).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadN_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) false false
      false (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4631, 4632, 4633] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 685 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4631, 4632, 4633] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run _ b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU u
      (memReady_regs hu hm))
end Ldursw

namespace Stur

abbrev form : Form :=
    .«stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => storeProg 4614 4615 (dsz x)
    x.Rn x.Rt (offset x) false false false rtU (tc x)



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
  show encode x &&& 0xBFE00C00#32 = 0xB8000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 687
    (decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨39, by change 39 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 687) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8000000#32 none 687 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 687 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 687 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v) s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:38248.107-38248.108" (execBody x) (bumpState
          4639 (bumpState 4638 (bumpState 4637 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only <;>
    (simp (config := {decide := true}) [
        decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false rtU (tc x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact storeN_run _ (by decide) _ x.Rn x.Rt (offset x) false false false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4637, 4638, 4639] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4637, 4638, 4639] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end Stur

namespace Sturb

abbrev form : Form := .«sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => storeProg 4614 4615 (dsz x)
    x.Rn x.Rt (offset x) false false false rtU (tc x)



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
  show encode x &&& 0xFFE00C00#32 = 0x38000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 688
    (decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨0, by change 0 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 688) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE00C00#32 0x38000000#32 none 688 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 688 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 688 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 0b00#2 s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:38338.107-38338.108" (execBody x) (bumpState
          4642 (bumpState 4641 (bumpState 4640 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (simp (config := {decide := true}) [
        decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false rtU (tc x)).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeN_run _ (by decide) _ x.Rn x.Rt (offset x) false false false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4640, 4641, 4642] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4640, 4641, 4642] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end Sturb

namespace Sturh

abbrev form : Form := .«sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => storeProg 4614 4615 (dsz x)
    x.Rn x.Rt (offset x) false false false rtU (tc x)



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
  show encode x &&& 0xFFE00C00#32 = 0x78000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 689
    (decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨1, by change 1 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 689) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE00C00#32 0x78000000#32 none 689 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 689 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 689 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b00#2 0b01#2 s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:38428.107-38428.108" (execBody x) (bumpState
          4645 (bumpState 4644 (bumpState 4643 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (simp (config := {decide := true}) [
        decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (rtU : Bool) (u : State) (hm : MemReady u) : execBody x rtU u =
    (storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false rtU (tc x)).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact storeN_run _ (by decide) _ x.Rn x.Rt (offset x) false false false rtU (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4643, 4644, 4645] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4643, 4644, 4645] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run b _ _ _ _ _ hb hm.nRW hm.aa64el0 (fun rtU u hu => exec x rtU u (memReady_regs
      hu hm))
end Sturh

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnscaled
