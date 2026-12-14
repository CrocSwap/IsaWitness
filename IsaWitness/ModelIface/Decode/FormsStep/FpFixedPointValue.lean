/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN

/-!
# Exact FP-to-fixed conversion (`FPToFixed`, `FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.FPType ArmFull.FPExc ArmFull.FPRounding
open IsaWitness.Std IsaWitness.Std.SimdAccess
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

private theorem modelGen_run_FPType (l : ChoiceLabel) :
    ModelGen.run .«FPType» l = undefined_FPType l () := rfl



def lowerBound (size : Format) (unsigned : Bool) : Int :=
  if unsigned then 0 else -((2 : Int) ^ (size.bits - 1))

def upperBound (size : Format) (unsigned : Bool) : Int :=
  (2 : Int) ^ (if unsigned then size.bits else size.bits - 1) - 1

def saturate (size : Format) (unsigned : Bool) (i : Int) : BitVec size.bits × Bool :=
  let lo := lowerBound size unsigned
  let hi := upperBound size unsigned
  let (result, overflow) :=
    if i >b hi then (hi, true) else if i <b lo then (lo, true) else (i, false)
  (Sail.get_slice_int size.bits result 0, overflow)

def saturationSites (unsigned : Bool) : List Nat :=
  if unsigned then [825, 826, 823, 824] else [825, 826, 821, 822]

variable {real : Type} [SailReal real] [SailReal.Laws real]

def nan (typ : FPType) : Bool := typ == .FPType_SNaN || typ == .FPType_QNaN

def finishing (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (fpcr : BitVec 64) : Effects (BitVec size.bits) := do
  if outcome.2 then
    Effects.signal .FPExc_InvalidOp fpcr
  else if inexact then
    Effects.signal .FPExc_Inexact fpcr
  pure outcome.1

inductive Rounding where
  | tiesEven | towardPositive | towardNegative | towardZero | tiesAway

def Rounding.model : Rounding → FPRounding
  | .tiesEven => .FPRounding_TIEEVEN
  | .towardPositive => .FPRounding_POSINF
  | .towardNegative => .FPRounding_NEGINF
  | .towardZero => .FPRounding_ZERO
  | .tiesAway => .FPRounding_TIEAWAY

def roundUp (mode : Rounding) (error : real) (floor : Int) : Bool :=
  match mode with
  | .tiesEven => gt_real error (1/2) ||
      (eq_real error (1/2) && ((BitVec.setWidth 1 (BitVec.join1 [integer_access floor 0])) == 1#1))
  | .towardPositive => bne error 0
  | .towardNegative => false
  | .towardZero => bne error 0 && floor <b 0
  | .tiesAway => gt_real error (1/2) || (eq_real error (1/2) && floor ≥b 0)

def scale (fraction : Nat) (value : real) : real :=
  match fraction with
  | 0 => value
  | n + 1 => mult_real value (real_power 2 (n + 1 : Nat))



theorem saturate_run (size : Format) (unsigned : Bool) (i : Int) (s : State) :
    SatQ i size.bits unsigned s = .ok (saturate size unsigned i)
      (BtiStep.bumpsState (saturationSites unsigned) s) := by
  have w16 : ((0 : Int) ≤b ((16 : Nat) : Int) - 1) = true := rfl
  have w32 : ((0 : Int) ≤b ((32 : Nat) : Int) - 1) = true := rfl
  have w64 : ((0 : Int) ≤b ((64 : Nat) : Int) - 1) = true := rfl
  cases size <;> cases unsigned <;>
    simp only [Format.bits, SatQ, SignedSatQ, UnsignedSatQ, Bool.false_eq_true,
      ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      ArmFull.assert, PreSail.assert, Sail.BitVec.castWidth_eq, BtiStep.bumpsState,
      List.foldl, saturationSites, bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      saturate, lowerBound, upperBound, integer_subrange, w16, w32, w64] <;> rfl

variable {real : Type} [SailReal real] [SailReal.Laws real]

private theorem scaleZero (value : real) : mult_real value (real_power 2 0) = value := by
  simp only [real_power, zpow, npow_eq_spec, realNpowSpec, mult_real, Laws.mul_one]

def resultBumps {α : Type} (sites : List Nat) (tail : Effects α) : Effects α :=
  sites.foldr Effects.bump tail

private def resultBumpsModel {α : Type} (sites : List Nat) (tail : SailM α) : SailM α :=
  sites.foldr (fun site next => do let _ ← occLabel site; next) tail

private theorem bumps_sail {α : Type} (sites : List Nat) (tail : Effects α) :
    (resultBumps sites tail).sail = resultBumpsModel sites tail.sail := by
  induction sites with
  | nil => rfl
  | cons site rest ih =>
    change (occLabel site >>= fun _ => (resultBumps rest tail).sail) =
      (occLabel site >>= fun _ => resultBumpsModel rest tail.sail)
    rw [ih]

private theorem bumpsModel_run {α : Type} (sites : List Nat) (tail : SailM α) (s : State) :
    resultBumpsModel sites tail s = tail (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih =>
    change EStateM.bind (occLabel site) (fun _ => resultBumpsModel rest tail) s =
      tail (BtiStep.bumpsState rest (bumpState site s))
    simp only [EStateM.bind, occLabel_run, ih]

private def finishingModel (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (fpcr : BitVec 64) : SailM (BitVec size.bits) := do
  if outcome.2 then
    FPProcessException .FPExc_InvalidOp fpcr
  else if inexact then
    FPProcessException .FPExc_Inexact fpcr
  pure outcome.1

private theorem finishing_sail (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (fpcr : BitVec 64) :
    (finishing size outcome inexact fpcr).sail = finishingModel size outcome inexact fpcr := by
  unfold finishing finishingModel
  simp only [Effects.sail_bind_effect, Effects.sail_if, Effects.sail_pure, Effects.sail_signal]
  rfl

private theorem scale_eq (fraction : Nat) (value : real) :
    mult_real value (real_power 2 (fraction : Int)) = scale fraction value := by
  cases fraction
  · exact scaleZero value
  · rfl

def fromUnpacked (size : Format) (fraction : Nat) (mode : Rounding) (unsigned : Bool)
    (input : FPType × BitVec 1 × real) (fpcr : BitVec 64) : Effects (BitVec size.bits) := do
  if nan input.1 then Effects.signal .FPExc_InvalidOp fpcr
  let scaled := scale fraction input.2.2
  let floor := round_down scaled
  let error := sub_real scaled (to_real floor)
  let inexact := bne error 0
  let rounded := if roundUp mode error floor then floor + 1 else floor
  .bump 1147 <| resultBumps (saturationSites unsigned)
    (finishing size (saturate size unsigned rounded) inexact fpcr)

private def fromUnpackedModel (size : Format) (fraction : Nat) (mode : Rounding) (unsigned : Bool)
    (input : FPType × BitVec 1 × real) (fpcr : BitVec 64) : SailM (BitVec size.bits) := do
  if nan input.1 then FPProcessException .FPExc_InvalidOp fpcr
  let scaled := scale fraction input.2.2
  let floor := round_down scaled
  let error := sub_real scaled (to_real floor)
  let inexact := bne error 0
  let rounded := if roundUp mode error floor then floor + 1 else floor
  let _ ← occLabel 1147
  let outcome ← SatQ rounded size.bits unsigned
  finishingModel size outcome inexact fpcr

omit [SailReal.Laws real] in
private theorem fromUnpacked_sail (size : Format) (fraction : Nat) (mode : Rounding) (unsigned :
  Bool)
    (input : FPType × BitVec 1 × real) (fpcr : BitVec 64) :
    (fromUnpacked size fraction mode unsigned input fpcr).sail = fromUnpackedModel size fraction
      mode unsigned input fpcr := by
  unfold fromUnpacked fromUnpackedModel
  simp only [Effects.sail_bind_effect, Effects.sail_if, Effects.sail_signal, Effects.sail_pure,
    Effects.sail, bumps_sail, finishing_sail, bind_assoc]
  funext s
  split
  all_goals
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, occLabel_run,
      bumpsModel_run, saturate_run]

def floatToIntegerScaled (fmt : Format) (size : Format) (fraction : Nat) (mode : Rounding)
  (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec size.bits) :=
  resultBumps [1142, 1143, 1144, 1145, 1146] <| do
    let alternative ← Effects.alternateFP
    let fpexc := !(alternative && _get_FPCRType_AH fpcr == 1#1)
    let input ← unpackWithExceptions (real := real) fmt op fpcr fpexc
    fromUnpacked size fraction mode unsigned input fpcr

private theorem ifBind {α β : Type} (p : Prop) [Decidable p]
    (m n : SailM α) (k : α → SailM β) :
    EStateM.bind (if p then m else n) k =
      if p then EStateM.bind m k else EStateM.bind n k := by
  split <;> rfl

private theorem deadBool {α : Type} (lbl : ChoiceLabel) (k : SailM α) :
    (undefined_bool_at lbl () >>= fun _ => k) = k := by
  funext s
  rfl

private theorem sourceWidth (fmt : Format) :
    ((fmt.bits == 16) || ((fmt.bits == 32) || (fmt.bits == 64))) = true := by
  cases fmt <;> rfl

private theorem destWidth (size : Format) :
    ((size.bits == 16) || ((size.bits == 32) || (size.bits == 64))) = true := by
  cases size <;> rfl

private def rawRound (rounding : FPRounding) (error : real) (floor : Int) (fallback : Bool) : Bool
  :=
    match rounding with
    | .FPRounding_TIEEVEN =>
      ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1 (BitVec.join1
        [(integer_access
                floor 0)])) == 1#1)))
    | .FPRounding_POSINF => (bne error (0))
    | .FPRounding_NEGINF => false
    | .FPRounding_ZERO => ((bne error (0)) && (floor <b 0))
    | .FPRounding_TIEAWAY =>
      ((gt_real error (1/2)) || ((eq_real error (1/2)) && (floor ≥b 0)))
    | _ => fallback

omit [SailReal.Laws real] in
private theorem rawRound_eq (mode : Rounding) (error : real) (floor : Int) (fallback : Bool) :
    rawRound mode.model error floor fallback = roundUp mode error floor := by
  cases mode <;> rfl

private def rawTail (size : Format) (fraction : Nat) (rounding : FPRounding) (is_unsigned : Bool)
    (w__3 : FPType × BitVec 1 × real) (fpcr : BitVec 64) : SailM (BitVec size.bits) := do
  let M := size.bits
  let fbits : Int := fraction
  let (tup__0, tup__1, tup__2) := (w__3 : (FPType × (BitVec 1) × real))
  let fptype : FPType := tup__0
  let sign : (BitVec 1) := tup__1
  let value_name : real := tup__2
  if (((BEq.beq fptype FPType_SNaN) || (BEq.beq fptype FPType_QNaN)) : Bool)
  then
    (do
      (FPProcessException FPExc_InvalidOp fpcr))
  else (pure (()))
  let value_name : real := (mult_real value_name (real_power (2) fbits))
  let int_result : Int := (round_down value_name)
  let error : real := (sub_real value_name (to_real int_result))
  let round_up ← (( do (undefined_bool_at (← occLabel 1147) ()) ) : SailM Bool )
  let round_up : Bool :=
    rawRound rounding error int_result round_up
  let int_result : Int :=
    if (round_up : Bool)
    then (int_result +i 1)
    else int_result
  let int_result : Int := int_result
  let w__4 ← (( do
    ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ int_result M is_unsigned)) ) :
    SailM ((BitVec M) × Bool) )
  let (tup__0, tup__1) := (w__4 : ((BitVec M) × Bool))
  let result : (BitVec M) := tup__0
  let overflow : Bool := tup__1
  if (overflow : Bool)
  then
    (do
      (FPProcessException FPExc_InvalidOp fpcr))
  else
    (do
      if ((bne error (0)) : Bool)
      then
        (do
          (FPProcessException FPExc_Inexact fpcr))
      else (pure (())))
  (pure ((Sail.BitVec.castWidth result)))

private theorem rawTail_eq (size : Format) (fraction : Nat) (mode : Rounding) (unsigned : Bool)
    (input : FPType × BitVec 1 × real) (fpcr : BitVec 64) :
    rawTail size fraction mode.model unsigned input fpcr = fromUnpackedModel size fraction mode
      unsigned input fpcr := by
  funext s
  simp only [rawTail, fromUnpackedModel, finishingModel, nan, scale_eq, map_eq_pure_bind,
    bind_assoc, pure_bind, Sail.BitVec.castWidth_eq, bind_pure, deadBool]
  cases hn : (input.1 == .FPType_SNaN || input.1 == .FPType_QNaN) <;>
    simp only [hn, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind, EStateM.bind,
      PreSail.chooseAt, occLabel_run, get, getThe, MonadStateOf.get, EStateM.get, pure,
        EStateM.pure, ifBind]
  all_goals
    simp only [PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get,
      pure, EStateM.pure, EStateM.bind, rawRound_eq, scale_eq] <;> rfl

private def rawModel (fmt size : Format) (fraction : Nat) (rounding : FPRounding) (is_unsigned :
  Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec size.bits) := do
  let M := size.bits
  let fbits : Int := fraction
  let fptype ← (( do (undefined_FPType (← occLabel 1142) ()) ) : SailM FPType )
  let overflow ← (( do (undefined_bool_at (← occLabel 1143) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1144)
      (Sail.Int.toNatChecked (M)))) ) : SailM (BitVec M) )
  let sign ← (( do (undefined_bitvector_at (← occLabel 1145) 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real_at (← occLabel 1146) ()) ) : SailM real )
  ArmFull.assert (((Sail.BitVec.length op) == 16) || (((Sail.BitVec.length op) == 32) ||
    ((Sail.BitVec.length
          op) == 64))) "sail-inputs/03-v8_base.sail:17857.41-17857.42"
  ArmFull.assert ((M == 16) || ((M == 32) || (M == 64)))
    "sail-inputs/03-v8_base.sail:17858.38-17858.39"
  ArmFull.assert (fbits ≥b 0) "sail-inputs/03-v8_base.sail:17859.21-17859.22"
  ArmFull.assert (bne rounding FPRounding_ODD) "sail-inputs/03-v8_base.sail:17860.37-17860.38"
  let altfp ← (( do
    (pure ((← do
          if ((← do
               (HaveAltFP ())) : Bool)
          then
            (do
              let w__1 ← (( do (UsingAArch32 ()) ) : SailM Bool )
              (pure (((! w__1) : Bool))))
          else (pure false)) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : SailM Bool )
  let fpexc : Bool := (! altfp)
  let w__3 ← (( do (FPUnpack__1 op fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  rawTail size fraction rounding is_unsigned w__3 fpcr

theorem floatToIntegerScaled_sail (fmt : Format) (size : Format) (fraction : Nat) (mode : Rounding)
  (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (floatToIntegerScaled (real := real) fmt size fraction mode unsigned op fpcr).sail =
      FPToFixed (real := real) op (fraction : Int) unsigned fpcr mode.model size.bits := by
  change (floatToIntegerScaled (real := real) fmt size fraction mode unsigned op fpcr).sail =
    rawModel fmt size fraction mode.model unsigned op fpcr
  unfold floatToIntegerScaled rawModel
  simp only [bumps_sail, Effects.sail_bind_effect, Effects.sail_alternateFP,
    unpackWithExceptions_sail, fromUnpacked_sail, rawTail_eq, Sail.BitVec.length, sourceWidth,
      destWidth,
    ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte, Effects.alternateModel,
      map_eq_pure_bind,
    bind_assoc, pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  funext s
  have frac : ((fraction : Int) ≥b 0) = true := decide_eq_true (Int.natCast_nonneg fraction)
  have legalMode : bne mode.model .FPRounding_ODD = true := by cases mode <;> rfl
  simp only [resultBumpsModel, List.foldr, bind, Bind.bind, EStateM.bind, occLabel_run,
    undefined_FPType,
    PreSail.internal_pick_at, PreSail.undefined_bitvector_at, PreSail.undefined_bool_at,
    undefined_real_at, PreSail.undefined_int_at, PreSail.undefined_nat_at, PreSail.chooseAt, get,
      getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, frac, legalMode, ite_true, ↓reduceIte]
  generalize hf : HaveAltFP ()
    (bumpState 1146 (bumpState 1145 (bumpState 1144 (bumpState 1143 (bumpState 1142 s))))) = enabled
  cases enabled with
  | error e out => rfl
  | ok yes out =>
    cases yes
    · rfl
    · simp only [Bool.true_eq, ↓reduceIte, EStateM.bind, EStateM.pure]
      cases UsingAArch32 () out <;> rfl

def floatToInteger (fmt : Format) (size : Format) (mode : Rounding) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec size.bits) :=
  floatToIntegerScaled (real := real) fmt size 0 mode unsigned op fpcr

theorem floatToInteger_sail (fmt : Format) (size : Format) (mode : Rounding) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (floatToInteger (real := real) fmt size mode unsigned op fpcr).sail =
      FPToFixed (real := real) op 0 unsigned fpcr mode.model size.bits :=
  floatToIntegerScaled_sail fmt size 0 mode unsigned op fpcr
end IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
