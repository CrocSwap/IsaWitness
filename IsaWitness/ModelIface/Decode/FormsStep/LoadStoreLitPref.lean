/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPrefKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPrefKit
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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref

namespace LdrLit

abbrev form : Form := .«ldr_lit_gen_aarch64_instrs_memory_literal_general»

structure Fields where
  v : BitVec 1
  imm19 : BitVec 19
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (0#1 +++ x.v) +++ 0b011000#6 +++ x.imm19 +++ x.Rt

/-- The transfer size in bytes. -/
def nbytes (x : Fields) : Nat := if x.v = 1#1 then 8 else 4

def offset (x : Fields) : BitVec 64 := sign_extend (x.imm19 +++ 0b00#2) 64

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_literal_general .MemOp_LOAD false (offset x) false (nbytes x)
      x.Rt.toNat false

def execProg (x : Fields) : Prog := litProg (nbytes x) false x.Rt (offset x)



private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = (0#1 +++ x.v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm19 (x : Fields) : (encode x).extractLsb' 5 19 = x.imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 19 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBF000000#32 = 0x18000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 624
    (decode_ldr_lit_gen_aarch64_instrs_memory_literal_general x.Rt x.imm19 (0#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBF000000#32 = 0x18000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨22, by change 22 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 624) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xBF000000#32 0x18000000#32 none 624 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 624 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldr_lit_gen_aarch64_instrs_memory_literal_general
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 19) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 624 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_imm19, field_opc]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldr_lit_gen_aarch64_instrs_memory_literal_general x.Rt x.imm19 (0#1 +++ x.v) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) s := by
  rcases x with ⟨v, imm19, Rt⟩
  rcases bit1_cases v with rfl | rfl
  · rw [show (0#1 +++ 0#1 : BitVec 2) = 0b00#2 from rfl]
    unfold decode_ldr_lit_gen_aarch64_instrs_memory_literal_general execBody nbytes
    rfl
  · rw [show (0#1 +++ 1#1 : BitVec 2) = 0b01#2 from rfl]
    unfold decode_ldr_lit_gen_aarch64_instrs_memory_literal_general execBody nbytes
    rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (litProg (nbytes x) false x.Rt (offset x)).run s
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [nbytes, h] <;>
    exact litLoad_run _ false (by decide) x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [] :=
  bti_eod_run decode_eq exec_eq
end LdrLit

namespace LdrswLit

abbrev form : Form := .«ldrsw_lit_aarch64_instrs_memory_literal_general»

structure Fields where
  imm19 : BitVec 19
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b011000#6 +++ x.imm19 +++ x.Rt

/-- The transfer size in bytes. -/
def nbytes (x : Fields) : Nat := 4

def offset (x : Fields) : BitVec 64 := sign_extend (x.imm19 +++ 0b00#2) 64

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_literal_general .MemOp_LOAD false (offset x) true (nbytes x)
      x.Rt.toNat false

def execProg (x : Fields) : Prog := litProg (nbytes x) true x.Rt (offset x)



private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm19 (x : Fields) : (encode x).extractLsb' 5 19 = x.imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 19 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFF000000#32 = 0x98000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 625
    (decode_ldrsw_lit_aarch64_instrs_memory_literal_general x.Rt x.imm19 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF000000#32 = 0x98000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨23, by change 23 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 625) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFF000000#32 0x98000000#32 none 625 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 625 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsw_lit_aarch64_instrs_memory_literal_general
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 19) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 625 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_imm19, field_opc]

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsw_lit_aarch64_instrs_memory_literal_general x.Rt x.imm19 0b10#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) s := by
  rcases x with ⟨imm19, Rt⟩
  simp (config := {decide := true}) [
      decode_ldrsw_lit_aarch64_instrs_memory_literal_general, execBody, nbytes, offset,
      bind, EStateM.bind, pure, EStateM.pure, Sail.Int.toNatChecked, Int.toNatChecked] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (litProg (nbytes x) true x.Rt (offset x)).run s
  unfold execBody
  simp only [nbytes]
  exact litLoad_run _ true (by decide) x.Rt (offset x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [] :=
  bti_eod_run decode_eq exec_eq
end LdrswLit

namespace PrfmLit

abbrev form : Form := .«prfm_lit_aarch64_instrs_memory_literal_general»

structure Fields where
  imm19 : BitVec 19
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b11#2 +++ 0b011000#6 +++ x.imm19 +++ x.Rt

/-- The transfer size in bytes. -/
def nbytes (x : Fields) : Nat := 4

def offset (x : Fields) : BitVec 64 := sign_extend (x.imm19 +++ 0b00#2) 64

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_literal_general .MemOp_PREFETCH false (offset x) false (nbytes x)
      x.Rt.toNat false

def execProg (x : Fields) : Prog := litPrefetchProg



private theorem field_opc (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm19 (x : Fields) : (encode x).extractLsb' 5 19 = x.imm19 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 19 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rt (x : Fields) : (encode x).extractLsb' 0 5 = x.Rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFF000000#32 = 0xD8000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 626
    (decode_prfm_lit_aarch64_instrs_memory_literal_general x.Rt x.imm19 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFF000000#32 = 0xD8000000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 5 < segments.length := by
    change 5 < 9
    decide
  let arm := List.get segments[5] ⟨24, by change 24 < 46; decide⟩
  have winner : segments[5].find? (fun entry => entry.route.see == 626) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 5 0xFF000000#32 0xD8000000#32 none 626 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 5 segmentIndex none 626 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_prfm_lit_aarch64_instrs_memory_literal_general
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 19) (Sail.BitVec.slice
        (encode x) 30 2)
    { s with regs := Register.SEE.set 626 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_imm19, field_opc]

private theorem decodeBody (x : Fields) (s : State) :
    decode_prfm_lit_aarch64_instrs_memory_literal_general x.Rt x.imm19 0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) s := by
  rcases x with ⟨imm19, Rt⟩
  simp (config := {decide := true}) [
      decode_prfm_lit_aarch64_instrs_memory_literal_general, execBody, nbytes, offset,
      bind, EStateM.bind, pure, EStateM.pure, Sail.Int.toNatChecked, Int.toNatChecked] <;> rfl

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (litPrefetchProg).run s
  unfold execBody
  simp only [nbytes]
  exact litPrefetch_run _ false (offset x) x.Rt.toNat s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [] :=
  bti_eod_run decode_eq exec_eq
end PrfmLit

namespace PrfmImm

abbrev form : Form := .«prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned»

structure Fields where
  imm12 : BitVec 12
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b11#2 +++ 0b111001#6 +++ 0b10#2 +++ x.imm12 +++ x.Rn +++ x.Rt

def offset (x : Fields) : BitVec 64 :=
  Sail.BitVec.zeroExtend x.imm12 64 <<< (((0b11#2 : BitVec 2).toNat : Nat) : Int)

/-- The execute; `sg` is the decode's signedness draw, which a prefetch never reads. -/
noncomputable def execBody (x : Fields) (sg : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_unsigned 64 .MemOp_PREFETCH x.Rn.toNat
      false
    (offset x) false 32 false sg x.Rt.toNat false false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := EodCases.eodW b (prefetchProg 4678 4679 x.Rn false)



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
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
  show encode x &&& 0xFFC00000#32 = 0xF9800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 716
    (decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12
        0b10#2 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFC00000#32 = 0xF9800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨2, by change 2 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 716) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFC00000#32 0xF9800000#32 none 716 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 716 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 10 12)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 716 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm12, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ sg,
    decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned x.Rt x.Rn x.imm12 0b10#2
        0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x sg)
        (bumpState 4682 (bumpState 4681 (bumpState 4680 s))) := by
  rcases x with ⟨imm12, Rn, Rt⟩
  refine ⟨?_, ?_⟩; rotate_left
  simp (config := {decide := true}) [
      decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, offset, bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl
  all_goals exact false

private theorem exec (x : Fields) (sg : Bool) (u : State) (hm : MemReady u) :
    execBody x sg u = (prefetchProg 4678 4679 x.Rn false).run u := by
  unfold execBody
  exact prefetchU_run 64 32 x.Rn (offset x) sg x.Rt.toNat false u hm

theorem decode_eq : EodDecodeEq form encode D [4680, 4681, 4682] := by
  intro b real _ x pc s ready hb
  obtain ⟨sg, hd⟩ := decodeBody x { s with regs := Register.SEE.set 716 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4680, 4681, 4682] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0 (exec x sg _ hm)
end PrfmImm

namespace PrfmReg

abbrev form : Form := .«prfm_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  optHi : BitVec 1
  optLo : BitVec 1
  S : BitVec 1
  Rn : BitVec 5
  rtHi : BitVec 2
  rtLo : BitVec 3
  /-- `Rt<4:3> = 11` is RPRFM. -/
  allowed : rtHi ≠ 0b11#2

def Fields.opt (x : Fields) : BitVec 3 := x.optHi +++ 0b1#1 +++ x.optLo
def Fields.Rt (x : Fields) : BitVec 5 := x.rtHi +++ x.rtLo

def encode (x : Fields) : BitVec 32 :=
  0b11#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b1#1 +++ x.Rm +++ x.optHi +++ 0b1#1 +++ x.optLo +++ x.S +++
      0b10#2 +++
    x.Rn +++ x.rtHi +++ x.rtLo

/-- The offset shift: `scale = 3` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then 3 else 0

/-- The execute; `sg` is the decode's signedness draw, which a prefetch never reads. -/
noncomputable def execBody (x : Fields) (sg : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register 64 (kind x.opt) x.Rm.toNat .MemOp_PREFETCH
    x.Rn.toNat false false 32 false (shiftOf x) sg x.Rt.toNat false false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := EodCases.eodW b (regPrefetchProg x.Rn x.Rm false)



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, Fields.opt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optHi (x : Fields) : (encode x).extractLsb' 15 1 = x.optHi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optLo (x : Fields) : (encode x).extractLsb' 13 1 = x.optLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_S (x : Fields) : (encode x).extractLsb' 12 1 = x.S := by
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
  simp only [encode, Fields.Rt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rtHi (x : Fields) : (encode x).extractLsb' 3 2 = x.rtHi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rtLo (x : Fields) : (encode x).extractLsb' 0 3 = x.rtLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE04C00#32 = 0xF8A04800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem bindingAt (x : Fields) (v : BitVec 32) (pinned : encode x &&& 0xFFE04C18#32 = v)
    (certificate : certifiedSegment catalog 6 0xFFE04C18#32 v none 661 = true) :
    Binding (encode x) 661
      (decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2
          0b11#2) := by
  constructor
  intro real _ pc s ready
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨13, by change 13 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 661) = some arm := by
    rfl
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 661 arm pinned
    (LdstRouting.restrictTop (encode_mask x) (by decide) (by decide)) lower (of_decide_eq_true
        ready) certificate winner
  rw [exactCall]
  change decode_prfm_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 661 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

private theorem binding (x : Fields) : Binding (encode x) 661
    (decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b11#2) := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtHi, rtLo, allowed⟩
  rcases bit2_cases rtHi with rfl | rfl | rfl | rfl
  · refine bindingAt _ 0xF8A04800#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · refine bindingAt _ 0xF8A04808#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · refine bindingAt _ 0xF8A04810#32 ?_ (by decide +kernel)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  · exact absurd rfl allowed

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf
  split <;> omega

/-- The decode's RPRFM test reads `Rt<4:3>`, which is `rtHi`. -/
private theorem rtTop (c : BitVec 2) (lo : BitVec 3) : Sail.BitVec.extractLsb (c +++ lo) 4 3 = c :=
    by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeExtend (opt : BitVec 3) :
    DecodeRegExtend opt = (pure (kind opt) : SailM ExtendType) := by
  funext s
  rcases opt with ⟨⟨v, hv⟩⟩; match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem decodeBody (x : Fields) (s : State) : ∃ sg,
    decode_prfm_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x sg)
        (bumpState 4568 (bumpState 4567 (bumpState 4566 s))) := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtHi, rtLo, allowed⟩
  rcases bit2_cases rtHi with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact absurd rfl allowed
  all_goals
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit1_cases optHi with rfl | rfl <;>
    rcases bit1_cases optLo with rfl | rfl <;>
    dsimp only [execBody, shiftOf, Fields.opt, Fields.Rt] <;>
    (refine ⟨?_, ?_⟩; rotate_left
     simp (config := {decide := true}) [
        decode_prfm_reg_aarch64_instrs_memory_single_general_register, Fields.Rt, Fields.opt,
            undefined_MemOp,
        decodeExtend, ArmFull.assert, PreSail.assert, rtTop,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, shiftOf,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)
  all_goals exact false

private theorem exec (x : Fields) (sg : Bool) (u : State) (hm : MemReady u) :
    execBody x sg u = (regPrefetchProg x.Rn x.Rm false).run u := by
  unfold execBody
  exact prefetchR_run 64 32 x.Rn x.Rm _ _ (shiftOf_le x) sg x.Rt.toNat false u hm

theorem decode_eq : EodDecodeEq form encode D [4566, 4567, 4568] := by
  intro b real _ x pc s ready hb
  obtain ⟨sg, hd⟩ := decodeBody x { s with regs := Register.SEE.set 661 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4566, 4567, 4568] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0 (exec x sg _ hm)
end PrfmReg

namespace Prfum

abbrev form : Form := .«prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b11#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b0#1 +++ x.imm9 +++ 0b00#2 +++ x.Rn +++ x.Rt

def offset (x : Fields) : BitVec 64 :=
  sign_extend x.imm9 64

/-- The execute; `sg` is the decode's signedness draw, which a prefetch never reads. -/
noncomputable def execBody (x : Fields) (sg : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal 64 .MemOp_PREFETCH
      x.Rn.toNat false
    (offset x) false 32 false sg x.Rt.toNat false false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := EodCases.eodW b (prefetchProg 4614 4615 x.Rn false)



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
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
  show encode x &&& 0xFFE00C00#32 = 0xF8800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 686
    (decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b10#2 0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xF8800000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨38, by change 38 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 686) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0xF8800000#32 none 686 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 686 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 686 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ sg,
    decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal x.Rt x.Rn
        x.imm9 0b10#2 0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x sg)
        (bumpState 4636 (bumpState 4635 (bumpState 4634 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  refine ⟨?_, ?_⟩; rotate_left
  simp (config := {decide := true}) [
      decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
          undefined_MemOp,
      undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
      PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, offset, bumpState,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          Sail.Int.toNatChecked,
      Int.toNatChecked, shiftl8, natCast_bne31] <;> rfl
  all_goals exact false

private theorem exec (x : Fields) (sg : Bool) (u : State) (hm : MemReady u) :
    execBody x sg u = (prefetchProg 4614 4615 x.Rn false).run u := by
  unfold execBody
  exact prefetchN_run 64 32 x.Rn (offset x) sg x.Rt.toNat false u hm

theorem decode_eq : EodDecodeEq form encode D [4634, 4635, 4636] := by
  intro b real _ x pc s ready hb
  obtain ⟨sg, hd⟩ := decodeBody x { s with regs := Register.SEE.set 686 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4634, 4635, 4636] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact eod_bind b _ _ _ hb hm.nRW hm.aa64el0 (exec x sg _ hm)
end Prfum

namespace Rprfm

abbrev form : Form := .«rprfm_reg_aarch64_instrs_memory_single_general_range»

structure Fields where
  Rm : BitVec 5
  optHi : BitVec 1
  optLo : BitVec 1
  S : BitVec 1
  Rn : BitVec 5
  rtLo : BitVec 3

def Fields.opt (x : Fields) : BitVec 3 := x.optHi +++ 0b1#1 +++ x.optLo
def Fields.Rt (x : Fields) : BitVec 5 := 0b11#2 +++ x.rtLo

def encode (x : Fields) : BitVec 32 :=
  0b11#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b1#1 +++ x.Rm +++ x.optHi +++ 0b1#1 +++ x.optLo +++ x.S +++
      0b10#2 +++
    x.Rn +++ 0b11#2 +++ x.rtLo

/-- The range-prefetch operation: `option<2>`, `option<0>`, `S`, `Rt<2:0>`. -/
def operation (x : Fields) : BitVec 6 := x.optHi +++ x.optLo +++ x.S +++ x.rtLo

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_range x.Rm.toNat x.Rn.toNat (operation x)

def execProg (x : Fields) : Prog := rangePrefetchProg x.Rn x.Rm



private theorem field_size (x : Fields) : (encode x).extractLsb' 30 2 = 0b11#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : (encode x).extractLsb' 22 2 = 0b10#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, Fields.opt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optHi (x : Fields) : (encode x).extractLsb' 15 1 = x.optHi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_optLo (x : Fields) : (encode x).extractLsb' 13 1 = x.optLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_S (x : Fields) : (encode x).extractLsb' 12 1 = x.S := by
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
  simp only [encode, Fields.Rt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rtLo (x : Fields) : (encode x).extractLsb' 0 3 = x.rtLo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE04C18#32 = 0xF8A04818#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 743
    (decode_rprfm_reg_aarch64_instrs_memory_single_general_range x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b11#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE04C18#32 = 0xF8A04818#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 7 < segments.length := by
    change 7 < 9
    decide
  let arm := List.get segments[7] ⟨19, by change 19 < 42; decide⟩
  have winner : segments[7].find? (fun entry => entry.route.see == 743) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 7 0xFFE04C18#32 0xF8A04818#32 none 743 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 7 segmentIndex none 743 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_rprfm_reg_aarch64_instrs_memory_single_general_range
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 743 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

/-- The decode's operation reads `Rt<2:0>`, which is `rtLo`. -/
private theorem rtBot (lo : BitVec 3) : Sail.BitVec.extractLsb (0b11#2 +++ lo) 2 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_rprfm_reg_aarch64_instrs_memory_single_general_range x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b11#2 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x) s := by
  rcases x with ⟨Rm, optHi, optLo, S, Rn, rtLo⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit1_cases optHi with rfl | rfl <;>
    rcases bit1_cases optLo with rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_rprfm_reg_aarch64_instrs_memory_single_general_range, Fields.Rt, Fields.opt, rtBot,
            execBody,
        operation, Sail.BitVec.access, Sail.BitVec.join1, bind, EStateM.bind, pure, EStateM.pure,
        Sail.Int.toNatChecked, Int.toNatChecked] <;> rfl)

theorem decode_eq : BtiDecodeEq encode execBody form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready, decodeBody]
  rfl

theorem exec_eq : ExecEqM execBody execProg := by
  intro x s hm
  change execBody x s = (rangePrefetchProg x.Rn x.Rm).run s
  exact rangePrefetch_run x.Rn x.Rm (operation x) s hm


theorem decode_eq_eod : EodDecodeEq form encode (fun b x => btiProg b (execProg x)) [] :=
  bti_eod_run decode_eq exec_eq
end Rprfm

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreLitPref
