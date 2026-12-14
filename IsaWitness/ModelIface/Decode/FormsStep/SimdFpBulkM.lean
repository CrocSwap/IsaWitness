/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue

/-!
# `FormsStep` for SIMD FCVTMS/FCVTMU (8 forms, D963)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkM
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


theorem step_fcvtmsHalfScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.mask =
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfScalar real bti .towardNegative false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨2, by change 2 < 41; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x5e79b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 299 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1) _
      = _
  rw [hrd, hrn, fixed12, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 299 s.regs }
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) rd rn 1#1 0#1 0#1 t =
    (bodyHalfScalar real bti .towardNegative false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 299 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfScalar, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmsFullScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.mask =
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.value)
    (hsz : fld word 22 1 = sz) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyFullScalar real bti .towardNegative false sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨3, by change 3 < 41; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x5e21b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 300 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 300 s.regs }
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) rd rn 1#1 sz 0#1 0#1 t =
    (bodyFullScalar real bti .towardNegative false sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 300 []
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
    unfold decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmsHalfVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.mask =
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfVector real bti .towardNegative false q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨4, by change 4 < 41; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0xe79b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 301 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 301 s.regs }
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) rd rn 1#1 0#1 0#1 q t =
    (bodyHalfVector real bti .towardNegative false q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 301 []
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
    unfold decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmsFullVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.mask =
      Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyFullVector real bti .towardNegative false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨5, by change 5 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0xe21b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 302 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 302 s.regs }
  change decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) rd rn 1#1 sz 0#1 0#1 q t =
    (bodyFullVector real bti .towardNegative false sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
      rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 302 []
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
    unfold decode_fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmuHalfScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.mask =
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfScalar real bti .towardNegative true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run
          s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨6, by change 6 < 41; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x7e79b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 303 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1) _
      = _
  rw [hrd, hrn, fixed12, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 303 s.regs }
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) rd rn 1#1 0#1 1#1 t =
    (bodyHalfScalar real bti .towardNegative true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 303 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases hp16 : featureAt t.regs .FEAT_FP16
  all_goals
    simp (config := { decide := true }) only [bodyHalfScalar, testRegs_run, HaveFP16Ext,
      feature_run, hp16, 
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmuFullScalar
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.mask =
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.value)
    (hsz : fld word 22 1 = sz) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd.seeIndex
        r) [.bInt .SEE]
        (bodyFullScalar real bti .towardNegative true sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨7, by change 7 < 41; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x7e21b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 304 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29]
  let t : State := { s with regs := Register.SEE.set 304 s.regs }
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    (real := real) rd rn 1#1 sz 0#1 1#1 t =
    (bodyFullScalar real bti .towardNegative true sz ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 304 []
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
    unfold decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmuHalfVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.mask =
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyHalfVector real bti .towardNegative true q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨8, by change 8 < 41; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0x2e79b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 305 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 23 1) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 305 s.regs }
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    (real := real) rd rn 1#1 0#1 1#1 q t =
    (bodyHalfVector real bti .towardNegative true q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 305 []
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
    unfold decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, hp16, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


theorem step_fcvtmuFullVector
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.mask =
      Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd.seeIndex
        r) [.bInt .SEE]
        (bodyFullVector real bti .towardNegative true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨9, by change 9 < 41; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x2e21b800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 306 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1)
      (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 306 s.regs }
  change decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    (real := real) rd rn 1#1 sz 0#1 1#1 q t =
    (bodyFullVector real bti .towardNegative true sz q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run
      t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 306 []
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
    unfold decode_fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    simp (config := { decide := true }) only [bulkModel, Geometry.lanes, Rounding.model,
      Format.bits, dataSize, nat, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      bind, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkM
