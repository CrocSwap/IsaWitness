/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf

/-!
# `FormsStep` for SIMD FP32/64 `FRINT*` (7 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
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
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntFloat
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

theorem step_frinta_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4304 bti false false .tiesAway false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨33, by change 33 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x2E218800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 443 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 443 s.regs }
  change decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 0#1 sz 0#1 1#1 q t =
    (sVectorProg real 4304 bti false false .tiesAway false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 443 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frinti_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4306 bti true false .tiesEven false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨35, by change 35 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x2EA19800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 445 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 445 s.regs }
  change decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 1#1 sz 1#1 1#1 q t =
    (sVectorProg real 4306 bti true false .tiesEven false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 445 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintm_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4308 bti false false .towardNegative false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨37, by change 37 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0E219800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 447 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 447 s.regs }
  change decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 1#1 sz 0#1 0#1 q t =
    (sVectorProg real 4308 bti false false .towardNegative false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 447 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintn_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4310 bti false false .tiesEven false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨39, by change 39 < 40; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0E218800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 449 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 449 s.regs }
  change decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 0#1 sz 0#1 0#1 q t =
    (sVectorProg real 4310 bti false false .tiesEven false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 449 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintp_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4312 bti false false .towardPositive false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨1, by change 1 < 42; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0EA18800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 451 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 451 s.regs }
  change decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 0#1 sz 1#1 0#1 q t =
    (sVectorProg real 4312 bti false false .towardPositive false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 451 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintx_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4314 bti true false .tiesEven true sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨3, by change 3 < 42; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x2E219800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 453 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 453 s.regs }
  change decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 1#1 sz 0#1 1#1 q t =
    (sVectorProg real 4314 bti true false .tiesEven true sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 453 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintz_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q sz : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.mask
      = Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round.seeIndex r) [.bInt
        .SEE]
        (sVectorProg real 4316 bti false false .towardZero false sz q
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨5, by change 5 < 42; decide⟩
  have hp : word &&& 0xBFBFFC00#32 = 0x0EA19800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 455 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have fixed23 : fld word 23 1 = 1#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 22 1) (fld word 23 1) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, fixed12, hsz, fixed23, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 455 s.regs }
  change decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (real :=
    real) rd rn 1#1 sz 1#1 0#1 q t =
    (sVectorProg real 4316 bti false false .towardZero false sz q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 455 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl <;> rcases b1 sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [sVectorProg, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
  all_goals
    first | rw [sAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round
    simp (config := { decide := true }) only [sExecute, SLayout.lanes, dataSize, Format.bits,
      bumpRegs, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
        show (1#1 +++ 1#1 +++ 0#1 : BitVec 3) = 6#3 from rfl,
      show (1#1 +++ 1#1 +++ 1#1 : BitVec 3) = 7#3 from rfl,
      fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntFloat
