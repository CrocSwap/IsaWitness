/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SHL/SLI/SRI scalar+vector (6 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeft

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


def shlScalarProg (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) : Prog :=
  if immh.getLsbD 3 then
    VectorResult.prog [4799] d (ShiftLeftScalar.value .scalar (leftAmount immh immb) n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def shlScalarModelFor (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) :
    SailM Unit :=
  if immh.getLsbD 3 then ShiftLeftScalar.model .scalar (leftAmount immh immb) d n
  else sailThrow (.Error_Undefined ())

def shlVecProg (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match immhLayout immh (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4799] d (ShiftLeft.value l (leftAmount immh immb) n)

private noncomputable def shlVecModelFor (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match immhLayout immh (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => ShiftLeft.model l (leftAmount immh immb) d n

def siScalarProg (right : Bool) (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) : Prog :=
  if immh.getLsbD 3 then
    VectorResult.prog [ShiftInsert.seedSite right, ShiftInsert.laneSite right] d
      (ShiftInsert.value .scalar right (if right then rightAmount immh immb else leftAmount immh
          immb) d n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def siScalarModelFor (right : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (d n : Fin 32) : SailM Unit :=
  if immh.getLsbD 3 then
    ShiftInsert.model .scalar right (if right then rightAmount immh immb else leftAmount immh
        immb) d n
  else sailThrow (.Error_Undefined ())

def siVecProg (right : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) :
    Prog :=
  match immhLayout immh (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [ShiftInsert.seedSite right, ShiftInsert.laneSite right] d
      (ShiftInsert.value (.vector l) right (if right then rightAmount immh immb else leftAmount
          immh immb) d n)

private noncomputable def siVecModelFor (right : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match immhLayout immh (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l =>
    ShiftInsert.model (.vector l) right (if right then rightAmount immh immb else leftAmount immh
        immb) d n
theorem step_shl_scalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_sisd
      = Form.value
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shl_advsimd_aarch64_instrs_vector_shift_left_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (shlScalarProg immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := shlScalarModelFor immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready
      hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨19, by change 19 < 43; decide⟩
    have hp : word &&& 0xFF80FC00#32 = 0x5F005400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 10 hseg none 812 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_shl_advsimd_aarch64_instrs_vector_shift_left_sisd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) _ = _
    rw [hrd, hrn, himmb, himmh]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_shl_advsimd_aarch64_instrs_vector_shift_left_sisd,
        shlScalarModelFor, ShiftLeftScalar.model, leftAmount, rightAmount, width1, width2, width3,
            width4, width5, width6, width7, width8, width9, width10, width11, width12, width13,
            width14, width15,
        Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases h3 : immh.getLsbD 3 = true
    · simp only [shlScalarModelFor, shlScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftLeftScalar.model_run (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [shlScalarModelFor, shlScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl
theorem step_sli_scalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd
      = Form.value
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (siScalarProg false immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := siScalarModelFor false immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨24, by change 24 < 43; decide⟩
    have hp : word &&& 0xFF80FC00#32 = 0x7F005400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 10 hseg none 817 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) _ = _
    rw [hrd, hrn, himmb, himmh]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd,
        siScalarModelFor, ShiftInsert.model, leftAmount, rightAmount, width1, width2, width3,
            width4, width5, width6, width7, width8, width9, width10, width11, width12, width13,
            width14, width15,
        Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases h3 : immh.getLsbD 3 = true
    · simp only [siScalarModelFor, siScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftInsert.model_run .scalar false (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [siScalarModelFor, siScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl
theorem step_sri_scalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd
      = Form.value
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (siScalarProg true immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := siScalarModelFor true immh immb ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 13 < segs.length := by change 13 < 16; decide
    let arm := segs[13].get ⟨36, by change 36 < 37; decide⟩
    have hp : word &&& 0xFF80FC00#32 = 0x7F004400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 13 hseg none 949 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) _ = _
    rw [hrd, hrn, himmb, himmh]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd,
        siScalarModelFor, ShiftInsert.model, leftAmount, rightAmount, width1, width2, width3,
            width4, width5, width6, width7, width8, width9, width10, width11, width12, width13,
            width14, width15,
        Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · by_cases h3 : immh.getLsbD 3 = true
    · simp only [siScalarModelFor, siScalarProg, h3, ↓reduceIte]
      exact hVR.result_run (Shape.legal .scalar)
        (ShiftInsert.model_run .scalar true (rightAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
    · simp only [siScalarModelFor, siScalarProg, h3, Bool.false_eq_true, ↓reduceIte]; rfl
theorem step_shl_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_simd
      = Form.value
      Form.shl_advsimd_aarch64_instrs_vector_shift_left_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shl_advsimd_aarch64_instrs_vector_shift_left_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (shlVecProg immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := shlVecModelFor immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready
      hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨20, by change 20 < 43; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x0F005400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 10 hseg none 813 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    change decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := { decide := true }) only [
        decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd,
        shlVecModelFor, ShiftLeft.model, immhLayout, leftAmount, rightAmount, width1, width2,
            width3, width4, width5, width6, width7, width8, width9, width10, width11, width12,
            width13, width14, width15,
        Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [shlVecModelFor, shlVecProg, hl]; rfl
    | some l =>
      simp only [shlVecModelFor, shlVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftLeft.model_run l (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
theorem step_sli_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd
      = Form.value
      Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (siVecProg false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := siVecModelFor false immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨25, by change 25 < 43; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x2F005400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 10 hseg none 818 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    change decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := { decide := true }) only [
        decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd,
        siVecModelFor, ShiftInsert.model, immhLayout, leftAmount, rightAmount, width1, width2,
            width3, width4, width5, width6, width7, width8, width9, width10, width11, width12,
            width13, width14, width15,
        Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [siVecModelFor, siVecProg, hl]; rfl
    | some l =>
      simp only [siVecModelFor, siVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftInsert.model_run (.vector l) false (leftAmount immh immb) ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])
theorem step_sri_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd
      = Form.value
      Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)
    (hnz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (siVecProg true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := siVecModelFor true immh immb q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
      ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨0, by change 0 < 36; decide⟩
    have hp : word &&& 0xBF80FC00#32 = 0x2F004400#32 := pinned
    have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 950 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      VectorArithShiftRightKernel.asimdimmGuards (VectorArithShiftRightKernel.rejects_asimdimm (by
          rw [← himmh] at hnz; exact hnz)) (by decide +kernel) rfl
    rw [hroute]
    change decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd
      (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 30 1) _ = _
    rw [hrd, hrn, himmb, himmh, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases immh_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hnz
    all_goals rcases widths q with rfl | rfl
    all_goals
      simp (config := { decide := true }) only [
        decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd,
        siVecModelFor, ShiftInsert.model, immhLayout, leftAmount, rightAmount, width1, width2,
            width3, width4, width5, width6, width7, width8, width9, width10, width11, width12,
            width13, width14, width15,
        Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, dataSize,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
  · cases hl : immhLayout immh (q == 1#1) with
    | none => simp only [siVecModelFor, siVecProg, hl]; rfl
    | some l =>
      simp only [siVecModelFor, siVecProg, hl]
      exact hVR.result_run (VectorArithShiftLeftKernel.dataSize_legal (q == 1#1))
        (ShiftInsert.model_run (.vector l) true (rightAmount immh immb) ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩) _
        (hRdy.preparedConfig ready _ [])


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeft
