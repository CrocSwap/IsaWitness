/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue

/-!
# `FormsStep` for SIMD FCVTNS/FCVTNU (8 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
open IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkN
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

def bodyHalfScalar (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (mode : Rounding) (uns : Bool) (d n : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FP16)
    (EodCases.eodW bti (bulkProgram (real := real) .half (.scalar .half) mode uns d n))
    (eodInvalid bti)

def bodyFullScalar (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (mode : Rounding) (uns : Bool) (sz : BitVec 1) (d n : Fin 32) : Prog :=
  if sz == 0#1 then
    EodCases.eodW bti (bulkProgram (real := real) .single (.scalar .single) mode uns d n)
  else
    EodCases.eodW bti (bulkProgram (real := real) .double (.scalar .double) mode uns d n)

def bodyHalfVector (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (mode : Rounding) (uns : Bool) (q : BitVec 1) (d n : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FP16)
    (EodCases.eodW bti (bulkProgram (real := real) .half (.vectorHalf (q == 1#1)) mode uns d n))
    (eodInvalid bti)

def bodyFullVector (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (mode : Rounding) (uns : Bool) (sz q : BitVec 1) (d n : Fin 32) : Prog :=
  if sz == 0#1 then
    EodCases.eodW bti (bulkProgram (real := real) .single (.vectorSingle (q == 1#1)) mode uns d n)
  else if q == 1#1 then
    EodCases.eodW bti (bulkProgram (real := real) .double .vectorDouble mode uns d n)
  else eodInvalid bti

private theorem valid_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) {w : Nat} (g : Geometry fmt w) (mode : Rounding) (uns : Bool)
    (d n : Fin 32) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (bulkProgram (real := real) fmt g mode uns d n)).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => bulkModel (real := real) fmt g mode uns d n) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (bulkModel_run fmt g mode uns d n s cfg)).symm


theorem step_fcvtnsHalfScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.mask =
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfScalar real bti .tiesEven false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s :=
          by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨10, by change 10 < 41; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x5e79a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 307 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1) _
      = _
  rw [hrd, hrn, fixed12, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 307 s.regs }
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) rd rn 0#1 0#1 0#1 t =
    (bodyHalfScalar real bti .tiesEven false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 307 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfScalar, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnsFullScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.mask =
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.value)
    (hsz : fld word 22 1 = sz) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyFullScalar real bti .tiesEven false sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s
          := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨11, by change 11 < 41; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x5e21a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 308 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 308 s.regs }
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) rd rn 0#1 sz 0#1 0#1 t =
    (bodyFullScalar real bti .tiesEven false sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 308 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [bodyFullScalar, testRegs_run, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnsHalfVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.mask =
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfVector real bti .tiesEven false q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s
          := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨12, by change 12 < 41; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0xe79a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 309 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 309 s.regs }
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) rd rn 0#1 0#1 0#1 q t =
    (bodyHalfVector real bti .tiesEven false q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 309 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfVector, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnsFullVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.mask =
      Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyFullVector real bti .tiesEven false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run
          s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨13, by change 13 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0xe21a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 310 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 310 s.regs }
  change decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) rd rn 0#1 sz 0#1 0#1 q t =
    (bodyFullVector real bti .tiesEven false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 310 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [bodyFullVector, testRegs_run, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnuHalfScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.mask =
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfScalar real bti .tiesEven true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s :=
          by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨14, by change 14 < 41; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x7e79a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 311 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1) _
      = _
  rw [hrd, hrn, fixed12, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 311 s.regs }
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) rd rn 0#1 0#1 1#1 t =
    (bodyHalfScalar real bti .tiesEven true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 311 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfScalar, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnuFullScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.mask =
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.value)
    (hsz : fld word 22 1 = sz) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyFullScalar real bti .tiesEven true sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s
          := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨15, by change 15 < 41; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x7e21a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 312 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 312 s.regs }
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) rd rn 0#1 sz 0#1 1#1 t =
    (bodyFullScalar real bti .tiesEven true sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 312 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [bodyFullScalar, testRegs_run, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnuHalfVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.mask =
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfVector real bti .tiesEven true q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s
          := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨16, by change 16 < 41; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0x2e79a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 313 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 313 s.regs }
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) rd rn 0#1 0#1 1#1 q t =
    (bodyHalfVector real bti .tiesEven true q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 313 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfVector, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtnuFullVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.mask =
      Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyFullVector real bti .tiesEven true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run
          s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨17, by change 17 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x2e21a800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 314 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 314 s.regs }
  change decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) rd rn 0#1 sz 0#1 1#1 q t =
    (bodyFullVector real bti .tiesEven true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 314 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [bodyFullVector, testRegs_run, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkN
