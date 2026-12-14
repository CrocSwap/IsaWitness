/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue

/-!
# `FormsStep` for scalar FP-to-Int/Fixed forms (12 forms, D963)

Covers:
- Unscaled rounding (8): `Fcvtas`, `Fcvtau`, `Fcvtms`, `Fcvtmu`, `Fcvtns`, `Fcvtnu`, `Fcvtps`,
  `Fcvtpu`.
- Unscaled toward-zero (2): `Fcvtzs`, `Fcvtzu` (int).
- Scaled fixed-point (2): `Fcvtzs`, `Fcvtzu` (fix).
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue.FixedImmediate
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpToFixed

variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def intSize (sf : BitVec 1) : IntSize :=
  if sf == 1#1 then .doubleword else .word

def unscaledTail (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (mode : Rounding) (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2)
    (rn rd : BitVec 5) : Prog :=
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (EodCases.eodW bti (programWithRounding (real := real) .half (intSize sf) rd
        ⟨rn.toNat, rn.isLt⟩ unsigned mode))
      (eodInvalid bti)
  | some .single =>
    EodCases.eodW bti (programWithRounding (real := real) .single (intSize sf) rd
      ⟨rn.toNat, rn.isLt⟩ unsigned mode)
  | some .double =>
    EodCases.eodW bti (programWithRounding (real := real) .double (intSize sf) rd
      ⟨rn.toNat, rn.isLt⟩ unsigned mode)

def unscaledBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (sites : List Nat) (mode : Rounding) (unsigned : Bool) (sf : BitVec 1)
    (ftype : BitVec 2) (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps sites (unscaledTail real bti mode unsigned sf ftype rn rd)

private theorem unscaledValid_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (mode : Rounding) (unsigned : Bool) (sf : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (programWithRounding (real := real) fmt (intSize sf) rd
      ⟨rn.toNat, rn.isLt⟩ unsigned mode)).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        executeWithRounding (real := real) fmt (intSize sf) rd
          ⟨rn.toNat, rn.isLt⟩ unsigned mode) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (executeWithRounding_run fmt (intSize sf) rd ⟨rn.toNat, rn.isLt⟩ unsigned mode s cfg)).symm

private theorem rejectSequence {α : Type} (tail : α → SailM Unit) (s : State) :
    EStateM.bind (EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => sailThrow (.Error_Undefined ()))) tail s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  simp only [EStateM.bind]
  cases h : __ArmCertEndOfDecode () s <;>
    simp only [h, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] <;> rfl

def scaledAccept (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (size : IntSize) (fraction : Fin size.bits) : Prog :=
  EodCases.eodW bti (programScaled (real := real) fmt size d n unsigned fraction)

def scaledByWidth (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (sf : BitVec 1) (scale : BitVec 6) : Prog :=
  if sf == 1#1 then scaledAccept real bti fmt unsigned d n .doubleword (doubleFraction scale)
  else if legal : scale.msb then
    scaledAccept real bti fmt unsigned d n .word (wordFraction scale legal)
  else eodInvalid bti

def scaledTail (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6)
    (rn rd : BitVec 5) : Prog :=
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (scaledByWidth real bti .half unsigned rd ⟨rn.toNat, rn.isLt⟩ sf scale)
      (eodInvalid bti)
  | some .single => scaledByWidth real bti .single unsigned rd ⟨rn.toNat, rn.isLt⟩ sf scale
  | some .double => scaledByWidth real bti .double unsigned rd ⟨rn.toNat, rn.isLt⟩ sf scale

def scaledBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (sites : List Nat) (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2)
    (scale : BitVec 6) (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps sites (scaledTail real bti unsigned sf ftype scale rn rd)

private noncomputable def rawWidth {real : Type} [SailReal real] (fmt : Format) (unsigned : Bool)
    (d : BitVec 5) (n : Fin 32) (sf : BitVec 1) (scale : BitVec 6) : SailM Unit := do
  if (sf == 0#1) && ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access scale 5])) == 0#1) then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else
    __ArmCertEndOfDecode ()
    execute_aarch64_instrs_float_convert_fix (real := real) d.toNat fmt.bits
      (Sail.Int.toNatChecked (64 -i (BitVec.toNat scale)))
      (Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int))
      n.val .FPConvOp_CVT_FtoI .FPRounding_ZERO unsigned

private theorem scaledByWidth_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (sf : BitVec 1) (scale : BitVec 6) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (scaledByWidth real bti fmt unsigned d n sf scale).run s =
      rawWidth (real := real) fmt unsigned d n sf scale s := by
  have acceptedRun (size : IntSize) (fraction : Fin size.bits) :
      (scaledAccept real bti fmt unsigned d n size fraction).run s =
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => executeScaled (real := real) fmt size d n unsigned fraction) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (executeScaled_run fmt size d n unsigned fraction s cfg)).symm
  rcases bit1_cases sf with rfl | rfl <;>
    cases h : scale.msb <;>
    simp (config := { decide := true }) only [scaledByWidth, rawWidth, scaleMsb, h,
      Bool.not_true, Bool.not_false, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
      Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte,
      eodInvalid_run _ _ hb cfg, acceptedRun, executeScaled,
      fracNat, fracBits, IntSize.bits, wordFraction, doubleFraction] <;> rfl

theorem step_fcvtas
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtas_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtas_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtas_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtas_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4199, 4200, 4201] .tiesAway false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨30, by change 30 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e240000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 284 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 4#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtas_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 284 s.regs }
  change decode_fcvtas_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 4#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4199, 4200, 4201] .tiesAway false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (4#3) 2 1 +++ (0#2) = 8#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (8#4) 3 2) == (0b00#2 : BitVec 2)) = false := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (8#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (4#3) 0]) == 1#1) = false := by decide
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4199, 4200, 4201] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 284 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .tiesAway false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtas_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtau
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtau_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtau_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtau_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtau_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4202, 4203, 4204] .tiesAway true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨31, by change 31 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e250000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 285 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 5#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtau_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 285 s.regs }
  change decode_fcvtau_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 5#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4202, 4203, 4204] .tiesAway true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (5#3) 2 1 +++ (0#2) = 8#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (8#4) 3 2) == (0b00#2 : BitVec 2)) = false := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (8#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (5#3) 0]) == 1#1) = true := by decide
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4202, 4203, 4204] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 285 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .tiesAway true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtau_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtms
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtms_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtms_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtms_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtms_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4205, 4206, 4207] .towardNegative false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨32, by change 32 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e300000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 286 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 0#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 2#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtms_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 286 s.regs }
  change decode_fcvtms_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 0#3 2#2 ftype sf t0 =
    (unscaledBody real bti [4205, 4206, 4207] .towardNegative false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (0#3) 2 1 +++ (2#2) = 2#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (2#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (2#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (0#3) 0]) == 1#1) = false := by decide
  have decodeRound : FPDecodeRounding 2#2 = (pure .FPRounding_NEGINF : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4205, 4206, 4207] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 286 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardNegative false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtms_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtmu
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtmu_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtmu_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtmu_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtmu_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4208, 4209, 4210] .towardNegative true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨33, by change 33 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e310000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 287 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 1#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 2#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtmu_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 287 s.regs }
  change decode_fcvtmu_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 1#3 2#2 ftype sf t0 =
    (unscaledBody real bti [4208, 4209, 4210] .towardNegative true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (1#3) 2 1 +++ (2#2) = 2#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (2#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (2#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (1#3) 0]) == 1#1) = true := by decide
  have decodeRound : FPDecodeRounding 2#2 = (pure .FPRounding_NEGINF : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4208, 4209, 4210] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 287 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardNegative true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtmu_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtns
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtns_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtns_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtns_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtns_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4211, 4212, 4213] .tiesEven false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨34, by change 34 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e200000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 288 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 0#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtns_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 288 s.regs }
  change decode_fcvtns_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 0#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4211, 4212, 4213] .tiesEven false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (0#3) 2 1 +++ (0#2) = 0#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (0#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (0#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (0#3) 0]) == 1#1) = false := by decide
  have decodeRound : FPDecodeRounding 0#2 = (pure .FPRounding_TIEEVEN : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4211, 4212, 4213] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 288 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .tiesEven false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtns_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtnu
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtnu_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtnu_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtnu_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtnu_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4214, 4215, 4216] .tiesEven true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨35, by change 35 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e210000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 289 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 1#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtnu_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 289 s.regs }
  change decode_fcvtnu_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 1#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4214, 4215, 4216] .tiesEven true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (1#3) 2 1 +++ (0#2) = 0#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (0#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (0#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (1#3) 0]) == 1#1) = true := by decide
  have decodeRound : FPDecodeRounding 0#2 = (pure .FPRounding_TIEEVEN : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4214, 4215, 4216] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 289 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .tiesEven true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtnu_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtps
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtps_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtps_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtps_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtps_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4217, 4218, 4219] .towardPositive false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨36, by change 36 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e280000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 290 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 0#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 1#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtps_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 290 s.regs }
  change decode_fcvtps_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 0#3 1#2 ftype sf t0 =
    (unscaledBody real bti [4217, 4218, 4219] .towardPositive false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (0#3) 2 1 +++ (1#2) = 1#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (1#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (1#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (0#3) 0]) == 1#1) = false := by decide
  have decodeRound : FPDecodeRounding 1#2 = (pure .FPRounding_POSINF : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4217, 4218, 4219] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 290 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardPositive false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtps_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtpu
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtpu_float_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtpu_float_aarch64_instrs_float_convert_int.mask =
      Form.fcvtpu_float_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtpu_float_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4220, 4221, 4222] .towardPositive true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨37, by change 37 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e290000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 291 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 1#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 1#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtpu_float_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 291 s.regs }
  change decode_fcvtpu_float_aarch64_instrs_float_convert_int (real := real)
    rd rn 1#3 1#2 ftype sf t0 =
    (unscaledBody real bti [4220, 4221, 4222] .towardPositive true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (1#3) 2 1 +++ (1#2) = 1#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (1#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (1#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (1#3) 0]) == 1#1) = true := by decide
  have decodeRound : FPDecodeRounding 1#2 = (pure .FPRounding_POSINF : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4220, 4221, 4222] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 291 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardPositive true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtpu_float_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtzs
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtzs_float_int_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtzs_float_int_aarch64_instrs_float_convert_int.mask =
      Form.fcvtzs_float_int_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtzs_float_int_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4223, 4224, 4225] .towardZero false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨38, by change 38 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e380000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 292 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 0#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 3#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtzs_float_int_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 292 s.regs }
  change decode_fcvtzs_float_int_aarch64_instrs_float_convert_int (real := real)
    rd rn 0#3 3#2 ftype sf t0 =
    (unscaledBody real bti [4223, 4224, 4225] .towardZero false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (0#3) 2 1 +++ (3#2) = 3#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (3#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (3#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (0#3) 0]) == 1#1) = false := by decide
  have decodeRound : FPDecodeRounding 3#2 = (pure .FPRounding_ZERO : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4223, 4224, 4225] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 292 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardZero false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtzs_float_int_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtzu
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtzu_float_int_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtzu_float_int_aarch64_instrs_float_convert_int.mask =
      Form.fcvtzu_float_int_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtzu_float_int_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4226, 4227, 4228] .towardZero true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨39, by change 39 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e390000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 293 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 1#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 3#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtzu_float_int_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 293 s.regs }
  change decode_fcvtzu_float_int_aarch64_instrs_float_convert_int (real := real)
    rd rn 1#3 3#2 ftype sf t0 =
    (unscaledBody real bti [4226, 4227, 4228] .towardZero true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (1#3) 2 1 +++ (3#2) = 3#4 := by decide
  have ftoiSelector : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (3#4) 3 2) == (0b00#2 : BitVec 2)) = true := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (3#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (1#3) 0]) == 1#1) = true := by decide
  have decodeRound : FPDecodeRounding 3#2 = (pure .FPRounding_ZERO : SailM FPRounding) := rfl
  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4226, 4227, 4228] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 293 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti .towardZero true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [unscaledValid_run real _ _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtzu_float_int_aarch64_instrs_float_convert_int
    simp only [selector, ftoiSelector, unsupported, unsignedBit, decodeRound, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [executeWithRounding, Rounding.model, intSize, IntSize.bits, Format.bits, nat,
      zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    try first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_fcvtzsFix
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtzs_float_fix_aarch64_instrs_float_convert_fix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtzs_float_fix_aarch64_instrs_float_convert_fix.mask =
      Form.fcvtzs_float_fix_aarch64_instrs_float_convert_fix.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hscale : fld word 10 6 = scale) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtzs_float_fix_aarch64_instrs_float_convert_fix.seeIndex r) [.bInt .SEE]
        (scaledBody real bti [4246, 4247, 4248] false sf ftype scale rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨37, by change 37 < 41; decide⟩
  have hp : word &&& 0x7f3f0000#32 = 0x1e180000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 334 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 0#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 3#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtzs_float_fix_aarch64_instrs_float_convert_fix (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 6) (fld word 16 3)
    (fld word 19 2) (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, hscale, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 334 s.regs }
  change decode_fcvtzs_float_fix_aarch64_instrs_float_convert_fix (real := real)
    rd rn scale 0#3 3#2 ftype sf t0 =
    (scaledBody real bti [4246, 4247, 4248] false sf ftype scale rn rd).run t0
  have selector : BitVec.setWidth 4 (Sail.BitVec.extractLsb 0#3 2 1 +++ 3#2) = 3#4 := by
    decide
  have signed : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access 0#3 0]) == 1#1) = false := by decide
  rw [scaledBody, bumps_run]
  let t := BtiStep.bumpsState [4246, 4247, 4248] t0
  have keep : t.regs = t0.regs := bumpsState_regs _ _
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 334 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [keep]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [keep]
  change _ = (scaledTail real bti false sf ftype scale rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [scaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := keep ▸ hp16
    first
    | rw [scaledByWidth_run real _ _ _ _ _ _ _ t hbT cfgT]
    | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtzs_float_fix_aarch64_instrs_float_convert_fix
    simp only [selector, signed, HaveFP16Ext, feature_run, hpS, hp16,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, feature_run, hpS, hp16, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
    try simp only [rawWidth, EStateM.bind, EStateM.pure]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t

theorem step_fcvtzuFix
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fcvtzu_float_fix_aarch64_instrs_float_convert_fix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fcvtzu_float_fix_aarch64_instrs_float_convert_fix.mask =
      Form.fcvtzu_float_fix_aarch64_instrs_float_convert_fix.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hscale : fld word 10 6 = scale) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set 
        Form.fcvtzu_float_fix_aarch64_instrs_float_convert_fix.seeIndex r) [.bInt .SEE]
        (scaledBody real bti [4249, 4250, 4251] true sf ftype scale rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨38, by change 38 < 41; decide⟩
  have hp : word &&& 0x7f3f0000#32 = 0x1e190000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 335 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 1#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 3#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fcvtzu_float_fix_aarch64_instrs_float_convert_fix (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 6) (fld word 16 3)
    (fld word 19 2) (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, hscale, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 335 s.regs }
  change decode_fcvtzu_float_fix_aarch64_instrs_float_convert_fix (real := real)
    rd rn scale 1#3 3#2 ftype sf t0 =
    (scaledBody real bti [4249, 4250, 4251] true sf ftype scale rn rd).run t0
  have selector : BitVec.setWidth 4 (Sail.BitVec.extractLsb 1#3 2 1 +++ 3#2) = 3#4 := by
    decide
  have signed : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access 1#3 0]) == 1#1) = true := by decide
  rw [scaledBody, bumps_run]
  let t := BtiStep.bumpsState [4249, 4250, 4251] t0
  have keep : t.regs = t0.regs := bumpsState_regs _ _
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 335 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [keep]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [keep]
  change _ = (scaledTail real bti true sf ftype scale rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [scaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := keep ▸ hp16
    first
    | rw [scaledByWidth_run real _ _ _ _ _ _ _ t hbT cfgT]
    | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_fcvtzu_float_fix_aarch64_instrs_float_convert_fix
    simp only [selector, signed, HaveFP16Ext, feature_run, hpS, hp16,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, feature_run, hpS, hp16, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
    try simp only [rawWidth, EStateM.bind, EStateM.pure]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpToFixed
