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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned

namespace LdrImmU

abbrev form : Form := .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  v : BitVec 1
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := (1#1 +++ x.v) +++ 0b111001#6 +++ 0b01#2 +++ x.imm12 +++ x.Rn
    +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< ((((1#1 +++ x.v) : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFC00000#32 = 0xB9400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 630
    (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFC00000#32 = 0xB9400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨28, by change 28 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 630) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBFC00000#32 0xB9400000#32 none 630 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 630 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 630 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b01#2 (1#1 +++ x.v) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4473 (bumpState 4472 (bumpState 4471 s))) := by
  rcases x with ⟨v, imm12, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only [execBody, dsz, regsz, offset] <;>
    simp (config := {decide := true}) [
      decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4471, 4472, 4473] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)).run s
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadU_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4471, 4472,
    4473] :=
  bti_eod_run decode_eq exec_eq
end LdrImmU

namespace LdrbImmU

abbrev form : Form := .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b00#2 +++ 0b111001#6 +++ 0b01#2 +++ x.imm12 +++ x.Rn +++
    x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b00#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFC00000#32 = 0x39400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 633
    (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b01#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x39400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨31, by change 31 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 633) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0x39400000#32 none 633 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 633 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 633 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 0b01#2
        0b00#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4482 (bumpState 4481 (bumpState 4480 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  simp (config := {decide := true}) [
      decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4480, 4481, 4482] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)).run s
  unfold execBody
  simp only [dsz, regsz]
  exact loadU_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4480, 4481,
    4482] :=
  bti_eod_run decode_eq exec_eq
end LdrbImmU

namespace LdrhImmU

abbrev form : Form := .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b01#2 +++ 0b111001#6 +++ 0b01#2 +++ x.imm12 +++ x.Rn +++
    x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b01#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFC00000#32 = 0x79400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 636
    (decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b01#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x79400000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨34, by change 34 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 636) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0x79400000#32 none 636 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 636 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 636 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 0b01#2
        0b01#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4491 (bumpState 4490 (bumpState 4489 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  simp (config := {decide := true}) [
      decode_ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4489, 4490, 4491] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) false x.Rn x.Rt (offset x)).run s
  unfold execBody
  simp only [dsz, regsz]
  exact loadU_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4489, 4490,
    4491] :=
  bti_eod_run decode_eq exec_eq
end LdrhImmU

namespace LdrsbImmU

abbrev form : Form := .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  v : BitVec 1
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b00#2 +++ 0b111001#6 +++ (1#1 +++ x.v) +++ x.imm12 +++ x.Rn
    +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b00#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFF800000#32 = 0x39800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 639
    (decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 (1#1
        +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF800000#32 = 0x39800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨37, by change 37 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 639) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFF800000#32 0x39800000#32 none 639 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 639 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 639 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 (1#1
        +++ x.v) 0b00#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4500 (bumpState 4499 (bumpState 4498 s))) := by
  rcases x with ⟨v, imm12, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    simp (config := {decide := true}) [
      decode_ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4498, 4499, 4500] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)).run s
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadU_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4498, 4499,
    4500] :=
  bti_eod_run decode_eq exec_eq
end LdrsbImmU

namespace LdrshImmU

abbrev form : Form := .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  v : BitVec 1
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b01#2 +++ 0b111001#6 +++ (1#1 +++ x.v) +++ x.imm12 +++ x.Rn
    +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b01#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFF800000#32 = 0x79800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 642
    (decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 (1#1
        +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF800000#32 = 0x79800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨40, by change 40 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 642) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFF800000#32 0x79800000#32 none 642 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 642 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 642 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 (1#1
        +++ x.v) 0b01#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4509 (bumpState 4508 (bumpState 4507 s))) := by
  rcases x with ⟨v, imm12, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    simp (config := {decide := true}) [
      decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4507, 4508, 4509] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)).run s
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadU_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4507, 4508,
    4509] :=
  bti_eod_run decode_eq exec_eq
end LdrshImmU

namespace LdrswImmU

abbrev form : Form := .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b10#2 +++ 0b111001#6 +++ 0b10#2 +++ x.imm12 +++ x.Rn +++
    x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b10#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFC00000#32 = 0xB9800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 645
    (decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b10#2 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0xB9800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨43, by change 43 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 645) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFFC00000#32 0xB9800000#32 none 645 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 645 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 645 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b10#2 0b10#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4518 (bumpState 4517 (bumpState 4516 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  simp (config := {decide := true}) [
      decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4516, 4517, 4518] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (loadUProg (dsz x) (regsz x) true x.Rn x.Rt (offset x)).run s
  unfold execBody
  simp only [dsz, regsz]
  exact loadU_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4516, 4517,
    4518] :=
  bti_eod_run decode_eq exec_eq
end LdrswImmU

namespace StrImmU

abbrev form : Form := .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  v : BitVec 1
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := (1#1 +++ x.v) +++ 0b111001#6 +++ 0b00#2 +++ x.imm12 +++ x.Rn
    +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< ((((1#1 +++ x.v) : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := storeUProg (dsz x) x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFC00000#32 = 0xB9000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 648
    (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFC00000#32 = 0xB9000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨0, by change 0 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 648) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFC00000#32 0xB9000000#32 none 648 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 648 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 648 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b00#2 (1#1 +++ x.v) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4527 (bumpState 4526 (bumpState 4525 s))) := by
  rcases x with ⟨v, imm12, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only [execBody, dsz, regsz, offset] <;>
    simp (config := {decide := true}) [
      decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4525, 4526, 4527] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (storeUProg (dsz x) x.Rn x.Rt (offset x)).run s
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact storeU_run _ (by decide) _ x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4525, 4526,
    4527] :=
  bti_eod_run decode_eq exec_eq
end StrImmU

namespace StrbImmU

abbrev form : Form := .«strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b00#2 +++ 0b111001#6 +++ 0b00#2 +++ x.imm12 +++ x.Rn +++
    x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b00#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := storeUProg (dsz x) x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFC00000#32 = 0x39000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 651
    (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b00#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x39000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨3, by change 3 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 651) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFC00000#32 0x39000000#32 none 651 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 651 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 651 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 0b00#2
        0b00#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4536 (bumpState 4535 (bumpState 4534 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  simp (config := {decide := true}) [
      decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4534, 4535, 4536] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (storeUProg (dsz x) x.Rn x.Rt (offset x)).run s
  unfold execBody
  simp only [dsz, regsz]
  exact storeU_run _ (by decide) _ x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4534, 4535,
    4536] :=
  bti_eod_run decode_eq exec_eq
end StrbImmU

namespace StrhImmU

abbrev form : Form := .«strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 := 0b01#2 +++ 0b111001#6 +++ 0b00#2 +++ x.imm12 +++ x.Rn +++
    x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b01#2 : BitVec 2).toNat : Nat) : Int)

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (x.Rn.toNat != 31) false false

def execProg (x : Fields) : Prog := storeUProg (dsz x) x.Rn x.Rt (offset x)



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

private theorem field_imm12 (x : Fields) : (encode x).extractLsb' 10 12 = x.imm12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 12 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xFFC00000#32 = 0x79000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 654
    (decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b00#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0x79000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨6, by change 6 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 654) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFC00000#32 0x79000000#32 none 654 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 654 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 654 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) :
    decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 0b00#2
        0b01#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x)
        (bumpState 4545 (bumpState 4544 (bumpState 4543 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  simp (config := {decide := true}) [
      decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset,
          bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [4543, 4544, 4545] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (storeUProg (dsz x) x.Rn x.Rt (offset x)).run s
  unfold execBody
  simp only [dsz, regsz]
  exact storeU_run _ (by decide) _ x.Rn x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [4543, 4544,
    4545] :=
  bti_eod_run decode_eq exec_eq
end StrhImmU

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnsigned
