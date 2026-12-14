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
# `FormsStep` for `VectorArithmetic` SHRN/RSHRN (2 forms) (ported D937 / D969)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftNarrow

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


def shrnProg (rnd : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog
    :=
  match immhNarrowLayout immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4740, 4741] d
      (RightNarrow.valueWithRounding l (narrowShift immh immb) rnd (q == 1#1) d n)

private noncomputable def shrnModelFor (rnd : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhNarrowLayout immh with
  | none => sailThrow (.Error_Undefined ())
  | some l => RightNarrow.modelWithRounding l (narrowShift immh immb) rnd (q == 1#1) d n
theorem step_shrn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical
      = Form.value
      Form.shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (shrnProg false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := shrnModelFor false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 9 < segs.length := by change 9 < 16; decide
    let arm := segs[9].get ⟨0, by change 0 < 36; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x0F008400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 9 hseg none 745 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 11 1 = 0#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
    change decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30
          1) _ = _
    rw [hrd, hrn, hop, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals simp (config := { decide := true }) only [
        decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
        shrnModelFor, RightNarrow.modelWithRounding, immhNarrowLayout, narrowShift, laneWidth,
        width1, width2, width3, width4, width5, width6, width7, width8, width9, width10, width11,
            width12, width13, width14, width15,
        Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhNarrowLayout immh with
    | none => simp only [shrnModelFor, shrnProg, hl]; rfl
    | some l =>
      simp only [shrnModelFor, shrnProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (RightNarrow.modelWithRounding_run l (narrowShift immh immb) false (q == 1#1)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
theorem step_rshrn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical
      = Form.value
      Form.rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical)
        r) [.bInt .SEE]
        (if immh == 0#4 then .raise (fun _ => .Error_See "asimdimm")
         else BtiStep.bumps [] (EodCases.eodW bti
          (shrnProg true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  by_cases hz : immh = 0#4
  · subst hz
    let segs := blocks (real := real) pc word
    have hseg : 8 < segs.length := by change 8 < 16; decide
    let arm := segs[8].get ⟨41, by change 41 < 42; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x0F008C00#32 := pinned
    have hroute := decodeCertified (real := real) pc s 8 hseg none 744 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 11 1 = 1#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
    change decode_rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30
          1) _ = _
    rw [hrd, hrn, hop, himmb, himmh, hq]
    simp only [decode_rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
        BitVec.reduceBEq, ↓reduceIte, Prog.run,
      bind, EStateM.bind, PreSail.sailThrow, EStateM.throw]; rfl
  · have hbz : (immh == 0#4) = false := by simp [hz]
    simp only [hbz, Bool.false_eq_true, ↓reduceIte]
    refine eodStep (m := shrnModelFor true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
        ready hbti ?_ ?_
    · let segs := blocks (real := real) pc word
      have hseg : 8 < segs.length := by change 8 < 16; decide
      let arm := segs[8].get ⟨41, by change 41 < 42; decide⟩
      have hp : word &&& 0xBF80FC00#32 = 0x0F008C00#32 := pinned
      have hroute := decodeCertified (real := real) pc s 8 hseg none 744 arm hp
        (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
        (by decide +kernel) rfl
      rw [hroute]
      have hop : fld word 11 1 = 1#1 := sliceOfMask (lo := 11) (len := 1) hp (by decide)
      change decode_rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical
        (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 30
            1) _ = _
      rw [hrd, hrn, hop, himmb, himmh, hq]
      have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
      rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hz
      all_goals rcases widths q with rfl | rfl
      all_goals simp (config := { decide := true }) only [
          decode_rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
          shrnModelFor, RightNarrow.modelWithRounding, immhNarrowLayout, narrowShift, laneWidth,
          width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
              width11, width12, width13, width14, width15,
          Layout.bits, Layout.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
    · cases hl : immhNarrowLayout immh with
      | none => simp only [shrnModelFor, shrnProg, hl]; rfl
      | some l =>
        simp only [shrnModelFor, shrnProg, hl]
        exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
          (RightNarrow.modelWithRounding_run l (narrowShift immh immb) true (q == 1#1)
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
          (hRdy.preparedConfig ready _ [])


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftNarrow
