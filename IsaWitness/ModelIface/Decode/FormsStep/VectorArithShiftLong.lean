/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SSHLL/USHLL (2 forms) (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLong

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


def sshllProg (uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) :
    Prog :=
  match immhNarrowLayout immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4982, 4983] d
      (WidenShift.value l (leftAmount immh immb) uns (q == 1#1) d n)

private noncomputable def sshllModelFor (uns : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhNarrowLayout immh with
  | none => sailThrow (.Error_Undefined ())
  | some l => WidenShift.model l (leftAmount immh immb) uns (q == 1#1) d n
theorem step_sshll {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sshll_advsimd_aarch64_instrs_vector_shift_left_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sshll_advsimd_aarch64_instrs_vector_shift_left_long
      = Form.value
      Form.sshll_advsimd_aarch64_instrs_vector_shift_left_long)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sshll_advsimd_aarch64_instrs_vector_shift_left_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (sshllProg false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := sshllModelFor false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨17, by change 17 < 36; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x0F00A400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 967 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
    change decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30
          1) _ = _
    rw [hrd, hrn, himmb, himmh, hu, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := { decide := true }) only [
        decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long,
        sshllModelFor, WidenShift.model, immhNarrowLayout, leftAmount, width1, width2, width3,
            width4, width5, width6, width7, width8, width9, width10, width11, width12, width13,
            width14, width15,
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhNarrowLayout immh with
    | none => simp only [sshllModelFor, sshllProg, hl]; rfl
    | some l =>
      simp only [sshllModelFor, sshllProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal true)
        (WidenShift.model_run l (leftAmount immh immb) false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
theorem step_ushll {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ushll_advsimd_aarch64_instrs_vector_shift_left_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ushll_advsimd_aarch64_instrs_vector_shift_left_long
      = Form.value
      Form.ushll_advsimd_aarch64_instrs_vector_shift_left_long)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ushll_advsimd_aarch64_instrs_vector_shift_left_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (sshllProg true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := sshllModelFor true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨18, by change 18 < 36; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x2F00A400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 968 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
    change decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30
          1) _ = _
    rw [hrd, hrn, himmb, himmh, hu, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := { decide := true }) only [
        decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long,
        sshllModelFor, WidenShift.model, immhNarrowLayout, leftAmount, width1, width2, width3,
            width4, width5, width6, width7, width8, width9, width10, width11, width12, width13,
            width14, width15,
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhNarrowLayout immh with
    | none => simp only [sshllModelFor, sshllProg, hl]; rfl
    | some l =>
      simp only [sshllModelFor, sshllProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal true)
        (WidenShift.model_run l (leftAmount immh immb) true (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLong
