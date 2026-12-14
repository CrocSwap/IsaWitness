/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue

/-!
# `FormsStep` for scalar `FRINT*` (7) and `FRINT32/64*` (4) = 11 forms (D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpRoundInt
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]

/-! ## Scalar `FRINT` (7 forms) -/

def riProg (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (precise : Bool) (mode : FpRounding) (d n : Fin 32) : Prog :=
  calculation fmt d d (SimdReg.readV n fmt.bits) (RI.compute (real := real) fmt mode precise)

private theorem ri_execute_run (real : Type) [SailReal real] [SailReal.Laws real]
    (fmt : Format) (precise : Bool) (mode : FpRounding) (d n : Fin 32)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_float_arithmetic_round_frint (real := real)
      d.val fmt.bits precise n.val mode.model s =
      (riProg real fmt precise mode d n).run s := by
  rw [riProg, calculation_run _ _ _ _ _ s ready]
  unfold execute_aarch64_instrs_float_arithmetic_round_frint calculationModel CheckFPEnabled64
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid := merging_run _ t cfg
    have destRead := readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    have srcRead := readV_run n fmt.bits fmt.legal mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, check, merged, choice, destRead,
        srcRead, fpcr_read_run, midSame, RI.compute_sail, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, Pure.pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, Zeros,
        map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq] <;>
      (first | rfl | split <;> (first | rfl | split <;> rfl))

def riAccept (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fmt : Format) (fixed : FpRounding) (precise : Bool)
    (d n : Fin 32) : Prog :=
  .bump site <| if current then
    .peek fpcrAt (fun fpcr => EodCases.eodW bti (riProg real fmt precise (RI_N.fpcrMode fpcr) d n))
  else EodCases.eodW bti (riProg real fmt precise fixed d n)

def riBody (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fixed : FpRounding) (precise : Bool)
    (ftype : BitVec 2) (d n : Fin 32) : Prog :=
  let accepted fmt := riAccept real site bti current fmt fixed precise d n
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (accepted .half) (eodInvalid bti)
  | some .single => accepted .single
  | some .double => accepted .double

private theorem riAccept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fmt : Format) (fixed : FpRounding) (precise : Bool)
    (d n : Fin 32) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (riAccept real site bti current fmt fixed precise d n).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        execute_aarch64_instrs_float_arithmetic_round_frint (real := real)
          d.val fmt.bits precise n.val
          (if current then RI_N.fpcrMode (fpcrAt s.regs) else fixed).model)
        (bumpState site s) := by
  unfold riAccept
  cases current <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Prog.run, bind, EStateM.bind,
      occLabel_run, get, getThe, MonadStateOf.get, EStateM.get]
  all_goals exact (hEod.eod_bind bti _ _ (bumpState site s) hb cfg.aarch64 cfg.aa64el0
    (ri_execute_run real fmt precise _ d n (bumpState site s) cfg)).symm

/-! ## Scalar `FRINT32/64` (4 forms) -/

def rinProg (real : Type) [SailReal real] [SailReal.Laws real]
    (width size : RI_N.Width) (mode : FpRounding) (d n : Fin 32) : Prog :=
  calculation width.format d d (SimdReg.readV n width.format.bits)
    (RI_N.compute (real := real) width size mode)

private theorem rin_execute_run (real : Type) [SailReal real] [SailReal.Laws real]
    (width size : RI_N.Width) (mode : FpRounding) (d n : Fin 32)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
      d.val width.format.bits size.bits n.val mode.model s =
      (rinProg real width size mode d n).run s := by
  rw [rinProg, calculation_run _ _ _ _ _ s ready]
  unfold execute_aarch64_instrs_float_arithmetic_round_frint_32_64 calculationModel CheckFPEnabled64
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid := merging_run _ t cfg
    have destRead := readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    have srcRead := readV_run n width.format.bits width.format.legal mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, check, merged, choice, destRead,
        srcRead, fpcr_read_run, midSame, RI_N.compute_sail, Bool.false_eq_true, Bool.true_eq,
        ↓reduceIte, Pure.pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, Zeros,
        map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq] <;>
      (first | rfl | split <;> (first | rfl | split <;> rfl))

def fpWidth (ftype : BitVec 1) : RI_N.Width :=
  if ftype == 1#1 then .doubleword else .word

def rinAccept (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (width size : RI_N.Width) (d n : Fin 32) : Prog :=
  if current then
    .peek fpcrAt (fun fpcr => EodCases.eodW bti (rinProg real width size (RI_N.fpcrMode fpcr) d n))
  else EodCases.eodW bti (rinProg real width size .towardZero d n)

def rinBody (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (size : RI_N.Width) (ftype : BitVec 1) (d n : Fin 32) : Prog :=
  testRegs (fun r => featureAt r .FEAT_FRINTTS)
    (rinAccept real bti current (fpWidth ftype) size d n) (eodInvalid bti)

private theorem rinAccept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (bti current : Bool) (width size : RI_N.Width) (d n : Fin 32)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (rinAccept real bti current width size d n).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        execute_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
          d.val width.format.bits size.bits n.val (RI_N.mode current (fpcrAt s.regs)).model) s := by
  unfold rinAccept RI_N.mode
  cases current <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Prog.run, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals exact (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (rin_execute_run real width size _ d n s cfg)).symm

theorem step_frinta
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinta_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinta_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frinta_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinta_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4317 bti false .tiesAway false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨6, by change 6 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E264000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 456 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 4#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frinta_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 456 s.regs }
  change decode_frinta_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 4#3 ftype t =
    (riBody real 4317 bti false .tiesAway false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 456 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinta_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frinti
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frinti_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frinti_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frinti_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frinti_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4318 bti true .tiesEven false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨7, by change 7 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E27C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 457 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 7#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frinti_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 457 s.regs }
  change decode_frinti_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 7#3 ftype t =
    (riBody real 4318 bti true .tiesEven false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 457 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frinti_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintm
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintm_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintm_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frintm_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintm_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4319 bti false .towardNegative false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨8, by change 8 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E254000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 458 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 2#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frintm_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 458 s.regs }
  change decode_frintm_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 2#3 ftype t =
    (riBody real 4319 bti false .towardNegative false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 458 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintm_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintn
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintn_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintn_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frintn_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintn_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4320 bti false .tiesEven false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨9, by change 9 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E244000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 459 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 0#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frintn_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 459 s.regs }
  change decode_frintn_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 0#3 ftype t =
    (riBody real 4320 bti false .tiesEven false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 459 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintn_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintp
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintp_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintp_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frintp_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintp_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4321 bti false .towardPositive false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨10, by change 10 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E24C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 460 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 1#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frintp_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 460 s.regs }
  change decode_frintp_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 1#3 ftype t =
    (riBody real 4321 bti false .towardPositive false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 460 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintp_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintx
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintx_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintx_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frintx_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintx_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4322 bti true .tiesEven true ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨11, by change 11 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E274000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 461 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 6#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frintx_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 461 s.regs }
  change decode_frintx_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 6#3 ftype t =
    (riBody real 4322 bti true .tiesEven true ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 461 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintx_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frintz
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frintz_float_aarch64_instrs_float_arithmetic_round_frint s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frintz_float_aarch64_instrs_float_arithmetic_round_frint.mask =
      Form.frintz_float_aarch64_instrs_float_arithmetic_round_frint.value)
    (hft : fld word 22 2 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frintz_float_aarch64_instrs_float_arithmetic_round_frint.seeIndex r) [.bInt .SEE]
        (riBody real 4323 bti false .towardZero false ftype
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨12, by change 12 < 42; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x1E25C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 462 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 3 = 3#3 := sliceOfMask (lo := 15) (len := 3) hp (by decide)
  rw [hroute]
  change decode_frintz_float_aarch64_instrs_float_arithmetic_round_frint (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 3) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, hft]
  let t : State := { s with regs := Register.SEE.set 462 s.regs }
  change decode_frintz_float_aarch64_instrs_float_arithmetic_round_frint (real :=
    real) rd rn 3#3 ftype t =
    (riBody real 4323 bti false .towardZero false ftype
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 462 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have bumpRegs (k : Nat) : (bumpState k t).regs = t.regs := rfl
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [riBody, Format.select, testRegs_run,
        hf, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [riAccept_run real _ _ _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frintz_float_aarch64_instrs_float_arithmetic_round_frint
    simp (config := { decide := true }) only [Format.bits, bumpRegs, HaveFP16Ext, feature_run, hf,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, fpcr_read_run, rounding_run,
      ← RI_N.mode_model, FPDecodeRounding, bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
      undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint32x
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.mask =
      Form.frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.value)
    (hft : fld word 22 1 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.seeIndex r) [.bInt
        .SEE]
        (rinBody real bti true .word ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨28, by change 28 < 40; decide⟩
  have hp : word &&& 0xFFBFFC00#32 = 0x1E28C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 438 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 1#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have ft2 : fld word 22 2 = 0#1 +++ ftype := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h23 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed23
    have h22 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hft
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append] at h23 h22 ⊢
    rcases i with _ | i
    · simpa using h22
    · rcases i with _ | i
      · simpa using h23
      · omega
  rw [hroute]
  change decode_frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, ft2]
  let t : State := { s with regs := Register.SEE.set 438 s.regs }
  change decode_frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real :=
    real) rd rn 1#2 (0#1 +++ ftype) t =
    (rinBody real bti true .word ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 438 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have f1 : ftype = 0#1 ∨ ftype = 1#1 := by
    have hlt := ftype.isLt
    rcases (by omega : ftype.toNat = 0 ∨ ftype.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases f1 with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [rinBody, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [rinAccept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64
    simp (config := { decide := true }) only [fpWidth, RI_N.Width.format, Format.bits,
      IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, HaveFrintExt,
      feature_run, hf, fpcr_read_run, rounding_run, ← RI_N.mode_model, bind, EStateM.bind, pure,
      EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint32z
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.mask =
      Form.frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.value)
    (hft : fld word 22 1 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.seeIndex r) [.bInt
        .SEE]
        (rinBody real bti false .word ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨29, by change 29 < 40; decide⟩
  have hp : word &&& 0xFFBFFC00#32 = 0x1E284000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 439 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 0#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have ft2 : fld word 22 2 = 0#1 +++ ftype := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h23 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed23
    have h22 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hft
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append] at h23 h22 ⊢
    rcases i with _ | i
    · simpa using h22
    · rcases i with _ | i
      · simpa using h23
      · omega
  rw [hroute]
  change decode_frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, ft2]
  let t : State := { s with regs := Register.SEE.set 439 s.regs }
  change decode_frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real :=
    real) rd rn 0#2 (0#1 +++ ftype) t =
    (rinBody real bti false .word ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 439 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have f1 : ftype = 0#1 ∨ ftype = 1#1 := by
    have hlt := ftype.isLt
    rcases (by omega : ftype.toNat = 0 ∨ ftype.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases f1 with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [rinBody, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [rinAccept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64
    simp (config := { decide := true }) only [fpWidth, RI_N.Width.format, Format.bits,
      IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, HaveFrintExt,
      feature_run, hf, fpcr_read_run, rounding_run, ← RI_N.mode_model, bind, EStateM.bind, pure,
      EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint64x
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.mask =
      Form.frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.value)
    (hft : fld word 22 1 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64.seeIndex r) [.bInt
        .SEE]
        (rinBody real bti true .doubleword ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨30, by change 30 < 40; decide⟩
  have hp : word &&& 0xFFBFFC00#32 = 0x1E29C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 440 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 3#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have ft2 : fld word 22 2 = 0#1 +++ ftype := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h23 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed23
    have h22 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hft
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append] at h23 h22 ⊢
    rcases i with _ | i
    · simpa using h22
    · rcases i with _ | i
      · simpa using h23
      · omega
  rw [hroute]
  change decode_frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, ft2]
  let t : State := { s with regs := Register.SEE.set 440 s.regs }
  change decode_frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real :=
    real) rd rn 3#2 (0#1 +++ ftype) t =
    (rinBody real bti true .doubleword ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 440 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have f1 : ftype = 0#1 ∨ ftype = 1#1 := by
    have hlt := ftype.isLt
    rcases (by omega : ftype.toNat = 0 ∨ ftype.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases f1 with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [rinBody, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [rinAccept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64
    simp (config := { decide := true }) only [fpWidth, RI_N.Width.format, Format.bits,
      IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, HaveFrintExt,
      feature_run, hf, fpcr_read_run, rounding_run, ← RI_N.mode_model, bind, EStateM.bind, pure,
      EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_frint64z
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 1) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.mask =
      Form.frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.value)
    (hft : fld word 22 1 = ftype) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64.seeIndex r) [.bInt
        .SEE]
        (rinBody real bti false .doubleword ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
          rn.isLt⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 7 < segs.length := by change 7 < 16; decide
  let arm := segs[7].get ⟨31, by change 31 < 40; decide⟩
  have hp : word &&& 0xFFBFFC00#32 = 0x1E294000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 7 hseg none 441 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed15 : fld word 15 2 = 2#2 := sliceOfMask (lo := 15) (len := 2) hp (by decide)
  have fixed23 : fld word 23 1 = 0#1 := sliceOfMask (lo := 23) (len := 1) hp (by decide)
  have ft2 : fld word 22 2 = 0#1 +++ ftype := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h23 := congrArg (fun w : BitVec 1 => w.getLsbD 0) fixed23
    have h22 := congrArg (fun w : BitVec 1 => w.getLsbD 0) hft
    simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append] at h23 h22 ⊢
    rcases i with _ | i
    · simpa using h22
    · rcases i with _ | i
      · simpa using h23
      · omega
  rw [hroute]
  change decode_frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 15 2) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed15, ft2]
  let t : State := { s with regs := Register.SEE.set 441 s.regs }
  change decode_frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 (real :=
    real) rd rn 2#2 (0#1 +++ ftype) t =
    (rinBody real bti false .doubleword ftype ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 441 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have f1 : ftype = 0#1 ∨ ftype = 1#1 := by
    have hlt := ftype.isLt
    rcases (by omega : ftype.toNat = 0 ∨ ftype.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases f1 with rfl | rfl
  all_goals
    cases hf : featureAt t.regs .FEAT_FRINTTS <;>
      simp (config := { decide := true }) only [rinBody, testRegs_run, hf,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [rinAccept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun]
    unfold decode_frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64
    simp (config := { decide := true }) only [fpWidth, RI_N.Width.format, Format.bits,
      IntSize.bits, RI_N.mode, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, HaveFrintExt,
      feature_run, hf, fpcr_read_run, rounding_run, ← RI_N.mode_model, bind, EStateM.bind, pure,
      EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpRoundInt
