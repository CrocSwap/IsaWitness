/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreSingleKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit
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

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg

namespace LdrReg

abbrev form : Form := .«ldr_reg_gen_aarch64_instrs_memory_single_general_register»

structure Fields where
  v : BitVec 1
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b01#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn
      +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := if x.v = 1#1 then 3 else 2

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4548, 4549, 4550] (regLoadProg (dsz x) (regsz x) false x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_v (x : Fields) : (encode x).extractLsb' 30 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0xB8600800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 655
    (decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm
        0b01#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8600800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨7, by change 7 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 655) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8600800#32 none 655 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 655 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 655 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b01#2
        (1#1 +++ x.v) s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4548, 4549, 4550] s) else
          regUndefM s) := by
  rcases x with ⟨v, Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;>
    (simp (config := {decide := true}) [
        decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, scale, h] <;>
    exact regLoad_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le
        x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrReg

namespace LdrbReg

abbrev form : Form := .«ldrb_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 0

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4551, 4552, 4553] (regLoadProg (dsz x) (regsz x) false x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x38600800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 656
    (decode_ldrb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b01#2
        0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38600800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨8, by change 8 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 656) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38600800#32 none 656 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 656 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrb_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 656 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b01#2
        0b00#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4551, 4552, 4553] s) else
          regUndefM s) := by
  rcases x with ⟨Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_ldrb_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  simp only [dsz, regsz, scale]
  exact regLoad_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x)
      u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrbReg

namespace LdrhReg

abbrev form : Form := .«ldrh_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b01#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 1

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4554, 4555, 4556] (regLoadProg (dsz x) (regsz x) false x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x78600800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 657
    (decode_ldrh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b01#2
        0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78600800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨9, by change 9 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 657) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78600800#32 none 657 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 657 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrh_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 657 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b01#2
        0b01#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4554, 4555, 4556] s) else
          regUndefM s) := by
  rcases x with ⟨Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_ldrh_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  simp only [dsz, regsz, scale]
  exact regLoad_run _ _ false (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x)
      u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrhReg

namespace LdrsbReg

abbrev form : Form := .«ldrsb_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  v : BitVec 1
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn
      +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 0

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) true x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4557, 4558, 4559] (regLoadProg (dsz x) (regsz x) true x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_v (x : Fields) : (encode x).extractLsb' 22 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x38A00800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 658
    (decode_ldrsb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm (1#1
        +++ x.v) 0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x38A00800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨10, by change 10 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 658) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x38A00800#32 none 658 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 658 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsb_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 658 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm (1#1 +++
        x.v) 0b00#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4557, 4558, 4559] s) else
          regUndefM s) := by
  rcases x with ⟨v, Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_ldrsb_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, scale, h] <;>
    exact regLoad_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x)
        u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrsbReg

namespace LdrshReg

abbrev form : Form := .«ldrsh_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  v : BitVec 1
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ (1#1 +++ x.v) +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn
      +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 32 else 64

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 1

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) true x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4560, 4561, 4562] (regLoadProg (dsz x) (regsz x) true x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_v (x : Fields) : (encode x).extractLsb' 22 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFA00C00#32 = 0x78A00800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 659
    (decode_ldrsh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm (1#1
        +++ x.v) 0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFA00C00#32 = 0x78A00800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨11, by change 11 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 659) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFA00C00#32 0x78A00800#32 none 659 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 659 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsh_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 659 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm (1#1 +++
        x.v) 0b01#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4560, 4561, 4562] s) else
          regUndefM s) := by
  rcases x with ⟨v, Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_ldrsh_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, scale, h] <;>
    exact regLoad_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x)
        u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrshReg

namespace LdrswReg

abbrev form : Form := .«ldrsw_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b10#2 +++ 0b111000#6 +++ 0b10#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 64

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 2

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_LOAD
    x.Rn.toNat false false (regsz x) false (shiftOf x) true x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4563, 4564, 4565] (regLoadProg (dsz x) (regsz x) true x.Rn x.Rt
      x.Rm (kind x.opt) (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0xB8A00800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 660
    (decode_ldrsw_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b10#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0xB8A00800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨12, by change 12 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 660) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0xB8A00800#32 none 660 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 660 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_ldrsw_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 660 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_ldrsw_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b10#2
        0b10#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4563, 4564, 4565] s) else
          regUndefM s) := by
  rcases x with ⟨Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_ldrsw_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regLoadProg (dsz
    x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  simp only [dsz, regsz, scale]
  exact regLoad_run _ _ true (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u
      hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end LdrswReg

namespace StrReg

abbrev form : Form := .«str_reg_gen_aarch64_instrs_memory_single_general_register»

structure Fields where
  v : BitVec 1
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  (1#1 +++ x.v) +++ 0b111000#6 +++ 0b00#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn
      +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := if x.v = 1#1 then 64 else 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := if x.v = 1#1 then 3 else 2

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_STORE
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4569, 4570, 4571] (regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt)
      (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_v (x : Fields) : (encode x).extractLsb' 30 1 = x.v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE00C00#32 = 0xB8200800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 662
    (decode_str_reg_gen_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm
        0b00#2 (1#1 +++ x.v)) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE00C00#32 = 0xB8200800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨14, by change 14 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 662) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xBFE00C00#32 0xB8200800#32 none 662 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 662 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_str_reg_gen_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 662 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_str_reg_gen_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b00#2
        (1#1 +++ x.v) s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4569, 4570, 4571] s) else
          regUndefM s) := by
  rcases x with ⟨v, Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases v with rfl | rfl <;>
    rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;>
    (simp (config := {decide := true}) [
        decode_str_reg_gen_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regStoreProg (dsz
    x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, scale, h] <;>
    exact regStore_run _ (by decide) _ x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end StrReg

namespace StrbReg

abbrev form : Form := .«strb_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b00#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 8

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 0

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_STORE
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4572, 4573, 4574] (regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt)
      (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x38200800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 663
    (decode_strb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b00#2
        0b00#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x38200800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨15, by change 15 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 663) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x38200800#32 none 663 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 663 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strb_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 663 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_strb_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b00#2
        0b00#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4572, 4573, 4574] s) else
          regUndefM s) := by
  rcases x with ⟨Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_strb_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regStoreProg (dsz
    x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  simp only [dsz, regsz, scale]
  exact regStore_run _ (by decide) _ x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end StrbReg

namespace StrhReg

abbrev form : Form := .«strh_reg_aarch64_instrs_memory_single_general_register»

structure Fields where
  Rm : BitVec 5
  opt : BitVec 3
  S : BitVec 1
  Rn : BitVec 5
  Rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0b01#2 +++ 0b111000#6 +++ 0b00#2 +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := 16

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := 32

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := 1

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

noncomputable def execBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat .MemOp_STORE
    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b [4575, 4576, 4577] (regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt)
      (shiftOf x))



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

private theorem field_Rm (x : Fields) : (encode x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opt (x : Fields) : (encode x).extractLsb' 13 3 = x.opt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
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
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xFFE00C00#32 = 0x78200800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem binding (x : Fields) : Binding (encode x) 664
    (decode_strh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b00#2
        0b01#2) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE00C00#32 = 0x78200800#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 6 < segments.length := by
    change 6 < 9
    decide
  let arm := List.get segments[6] ⟨16, by change 16 < 40; decide⟩
  have winner : segments[6].find? (fun entry => entry.route.see == 664) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 6 0xFFE00C00#32 0x78200800#32 none 664 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 6 segmentIndex none 664 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready)
        certificate winner
  rw [exactCall]
  change decode_strh_reg_aarch64_instrs_memory_single_general_register
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode
        x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    { s with regs := Register.SEE.set 664 s.regs } = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc,
      field_size]

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

private theorem decodeBody (x : Fields) (s : State) :
    decode_strh_reg_aarch64_instrs_memory_single_general_register x.Rt x.Rn x.S x.opt x.Rm 0b00#2
        0b01#2 s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState [4575, 4576, 4577] s) else
          regUndefM s) := by
  rcases x with ⟨Rm, opt, S, Rn, Rt⟩
  rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := {decide := true}) [
        decode_strh_reg_aarch64_instrs_memory_single_general_register, undefined_MemOp, regOkM,
            regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz,
            scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet,
            MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
            Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl)

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = (regStoreProg (dsz
    x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)).run u := by
  unfold execBody
  simp only [dsz, regsz, scale]
  exact regStore_run _ (by decide) _ x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u hm

theorem decode_eq : EodDecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))
end StrhReg

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreReg
