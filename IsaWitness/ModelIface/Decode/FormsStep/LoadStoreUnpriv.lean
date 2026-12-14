/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnprivKit

/-! # `FormsStep.LoadStoreUnpriv`: mechanically ported v10 `decode_eq` for all 9 Unpriv forms -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnprivKit
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtr

abbrev form : Form := .«ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xBFE00C00#32 = 0xB8400800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 669
    (decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8400800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨21, by change 21 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 669) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8400800#32 none 669 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 669 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 669 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn x.imm9
        0b01#2 (1#1 +++ x.v) s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:36647.113-36647.114" (execBody x) (bumpState
          4587 (bumpState 4586 (bumpState 4585 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadUP_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4585, 4586, 4587] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 669 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4585, 4586, 4587] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtr

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrb

abbrev form : Form := .«ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xFFE00C00#32 = 0x38400800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 670
    (decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b01#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38400800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨22, by change 22 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 670) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38400800#32 none 670 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 670 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 670 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b01#2 0b00#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:36733.113-36733.114" (execBody x) (bumpState
          4590 (bumpState 4589 (bumpState 4588 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadUP_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4588, 4589, 4590] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 670 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4588, 4589, 4590] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrb

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrh

abbrev form : Form := .«ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xFFE00C00#32 = 0x78400800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 671
    (decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b01#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78400800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨23, by change 23 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 671) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78400800#32 none 671 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 671 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 671 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b01#2 0b01#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:36819.113-36819.114" (execBody x) (bumpState
          4593 (bumpState 4592 (bumpState 4591 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadUP_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4591, 4592, 4593] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 671 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4591, 4592, 4593] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrh

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsb

abbrev form : Form := .«ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xFFA00C00#32 = 0x38800800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 672
    (decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x38800800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨24, by change 24 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 672) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x38800800#32 none 672 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 672 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 672 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b00#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:36905.113-36905.114" (execBody x) (bumpState
          4596 (bumpState 4595 (bumpState 4594 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadUP_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4594, 4595, 4596] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 672 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4594, 4595, 4596] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsb

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsh

abbrev form : Form := .«ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xFFA00C00#32 = 0x78800800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 673
    (decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x78800800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨25, by change 25 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 673) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x78800800#32 none 673 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 673 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 673 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 (1#1 +++ x.v) 0b01#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:36991.113-36991.114" (execBody x) (bumpState
          4599 (bumpState 4598 (bumpState 4597 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact loadUP_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4597, 4598, 4599] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 673 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4597, 4598, 4599] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsh

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsw

abbrev form : Form := .«ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (wb wbU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_LOAD
      x.Rn.toNat false
    (offset x) false (regsz x) false true x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapLD b false fun _ _ => Prog.bump 4583 (loadProg 4584
    1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc x))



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
  show encode x &&& 0xFFE00C00#32 = 0xB8800800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 674
    (decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b10#2 0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xB8800800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨26, by change 26 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 674) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0xB8800800#32 none 674 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 674 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 674 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : ∃ c0,
    decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b10#2 0b10#2 s =
      wbDecodeLD c0 false "sail-inputs/15-instrs64.sail:37077.113-37077.114" (execBody x) (bumpState
          4602 (bumpState 4601 (bumpState 4600 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (refine ⟨?_, ?_⟩; rotate_left; (simp (config := {decide := true}) [
        decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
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
    u = (Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false
    false (tc x))).run u := by
  unfold execBody
  simp only [dsz, regsz]
  exact loadUP_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4600, 4601, 4602] := by
  intro b real _ x pc s ready hb
  obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set 674 s.regs }
  rw [(binding x).dispatch real pc s (ready_see form s ready), hd]
  have hm := memReady_decode form.seeIndex [4600, 4601, 4602] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeLD_run_noOverlap _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun wb wbU u hu => exec x wb wbU
      u (memReady_regs hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Ldtrsw

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttr

abbrev form : Form := .«sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  v : BitVec 1
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => Prog.bump 4583 (storeProg
    4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))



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
  show encode x &&& 0xBFE00C00#32 = 0xB8000800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 675
    (decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8000800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨27, by change 27 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 675) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8000800#32 none 675 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 675 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 675 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn x.imm9
        0b00#2 (1#1 +++ x.v) s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:37182.107-37182.108" (execBody x) (bumpState
          4605 (bumpState 4604 (bumpState 4603 s))) := by
  rcases x with ⟨v, imm9, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    dsimp only <;>
    (simp (config := {decide := true}) [
        decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x false u = (Prog.bump
    4583 (storeProg 4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))).run u :=
    by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>
    exact storeUP_run _ (by decide) _ x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4603, 4604, 4605] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4603, 4604, 4605] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run_noOverlap b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs
      hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttr

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrb

abbrev form : Form := .«sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => Prog.bump 4583 (storeProg
    4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))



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
  show encode x &&& 0xFFE00C00#32 = 0x38000800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 676
    (decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b00#2 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38000800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨28, by change 28 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 676) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38000800#32 none 676 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 676 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 676 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b00#2 0b00#2 s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:37268.107-37268.108" (execBody x) (bumpState
          4608 (bumpState 4607 (bumpState 4606 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (simp (config := {decide := true}) [
        decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x false u = (Prog.bump
    4583 (storeProg 4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact storeUP_run _ (by decide) _ x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4606, 4607, 4608] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4606, 4607, 4608] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run_noOverlap b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs
      hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrb

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrh

abbrev form : Form := .«sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv»

structure Fields where
  imm9 : BitVec 9
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b0#1 +++ x.imm9 +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31

noncomputable def execBody (x : Fields) (rtU : Bool) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv (dsz x) .MemOp_STORE
      x.Rn.toNat false
    (offset x) false (regsz x) rtU false x.Rt.toNat (tc x) false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := wbOverlapST b false fun rtU => Prog.bump 4583 (storeProg
    4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))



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
  show encode x &&& 0xFFE00C00#32 = 0x78000800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 677
    (decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b00#2 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78000800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨29, by change 29 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 677) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78000800#32 none 677 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 677 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 677 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

private theorem decodeBody (x : Fields) (s : State) : 
    decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv x.Rt x.Rn
        x.imm9 0b00#2 0b01#2 s =
      wbDecodeST false "sail-inputs/15-instrs64.sail:37354.107-37354.108" (execBody x) (bumpState
          4611 (bumpState 4610 (bumpState 4609 s))) := by
  rcases x with ⟨imm9, Rn, Rt⟩
  (simp (config := {decide := true}) [
        decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv,
            undefined_MemOp, wbDecodeLD, wbDecodeST, tc,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            offset,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x false u = (Prog.bump
    4583 (storeProg 4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x))).run u :=
    by
  unfold execBody
  simp only [dsz, regsz]
  exact storeUP_run _ (by decide) _ x.Rn x.Rt (offset x) (tc x) u hm

theorem decode_eq : EodDecodeEq form encode D [4609, 4610, 4611] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [4609, 4610, 4611] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact wbDecodeST_run_noOverlap b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs
      hu hm))
end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnpriv.Sttrh
