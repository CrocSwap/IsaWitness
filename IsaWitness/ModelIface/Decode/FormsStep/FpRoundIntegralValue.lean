/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds

/-!
# `FPRoundInt` and `FPRoundIntN` typed effects (`FormsStep`, D963)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

private theorem modelGen_run_FPType (l : ChoiceLabel) :
    ModelGen.run .«FPType» l = undefined_FPType l () := rfl

inductive IntSize where
  | word | doubleword

@[reducible] def IntSize.bits : IntSize → Nat
  | .word => 32
  | .doubleword => 64

inductive FpRounding where
  | tiesEven | towardPositive | towardNegative | towardZero | tiesAway

def FpRounding.model : FpRounding → FPRounding
  | .tiesEven => .FPRounding_TIEEVEN
  | .towardPositive => .FPRounding_POSINF
  | .towardNegative => .FPRounding_NEGINF
  | .towardZero => .FPRounding_ZERO
  | .tiesAway => .FPRounding_TIEAWAY

def fpRoundUp {real : Type} [SailReal real] (mode : FpRounding) (error : real) (floor : Int) :
    Bool :=
  match mode with
  | .tiesEven => gt_real error (1/2) ||
      (eq_real error (1/2) &&
        ((BitVec.setWidth 1 (BitVec.join1 [integer_access floor 0])) == 1#1))
  | .towardPositive => bne error 0
  | .towardNegative => false
  | .towardZero => bne error 0 && floor <b 0
  | .tiesAway => gt_real error (1/2) || (eq_real error (1/2) && floor ≥b 0)

namespace RI_N
abbrev Width := IntSize

@[reducible] def Width.format : Width → Format
  | .word => .single
  | .doubleword => .double

def fpcrMode (fpcr : BitVec 64) : FpRounding :=
  match (_get_FPCRType_RMode fpcr).toNat with
  | 0 => .tiesEven
  | 1 => .towardPositive
  | 2 => .towardNegative
  | _ => .towardZero

def mode (current : Bool) (fpcr : BitVec 64) : FpRounding :=
  if current then fpcrMode fpcr else .towardZero

def indefinite (width size : Width) : BitVec width.format.bits :=
  match width, size with
  | .word, .word => 0xcf000000#32
  | .word, .doubleword => 0xdf000000#32
  | .doubleword, .word => 0xc1e0000000000000#64
  | .doubleword, .doubleword => 0xc3e0000000000000#64

def outOfRange (size : Width) (n : Int) : Bool :=
  let bound : Int := 2 ^ (size.bits - 1)
  (n >b (bound - 1)) || (n <b -bound)

variable {real : Type} [SailReal real] [SailReal.Laws real]

def increment (mode : FpRounding) (error : real) (floor : Int) : Bool :=
  match mode with
  | .tiesEven => gt_real error (1/2) || (eq_real error (1/2) &&
      ((BitVec.setWidth 1 (BitVec.join1 [integer_access floor 0])) == 1#1))
  | .towardPositive => bne error 0
  | .towardNegative => false
  | .towardZero => bne error 0 && floor <b 0
  | .tiesAway => gt_real error (1/2) || (eq_real error (1/2) && floor ≥b 0)

def invalid (width size : Width) (fpcr : BitVec 64) : Effects (BitVec width.format.bits) := do
  Effects.signal .FPExc_InvalidOp fpcr
  pure (indefinite width size)

def entrySites : List Nat := [1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114]

theorem mode_model (fpcr : BitVec 64) : (fpcrMode fpcr).model = rounding fpcr := by
  unfold fpcrMode rounding
  generalize (_get_FPCRType_RMode fpcr).toNat = index
  rcases index with _ | _ | _ | index <;> rfl

theorem outOfRange_limit (size : Width) (n : Int) (ok : outOfRange size n = false) :
    n.natAbs < (2 : Nat) ^ 8192 := by
  have small : n.natAbs < (2 : Nat) ^ 64 := by
    cases size <;> simp only [outOfRange, IntSize.bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Int.not_lt] at ok <;> omega
  exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by decide))

variable {real : Type} [SailReal real] [SailReal.Laws real]

def zeroOrRound (width size : Width) (sgn : BitVec 1) (n : Int)
    (ok : outOfRange size n = false) (fpcr : BitVec 64) : Effects (BitVec width.format.bits) :=
  let operand : real := to_real n
  if hz : eq_real operand 0 = true then .pure (zero width.format sgn)
  else
    let input : RoundInput operand :=
      ⟨fun h => hz ((Laws.beq_iff _ _).mpr h), ⟨BoundedRatio.integer n 8192 (outOfRange_limit size
        n ok)⟩⟩
    round width.format operand input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) .FPRounding_ZERO
      true

private theorem zero_sail (width : Width) (sgn : BitVec 1) :
    FPZero sgn width.format.bits = (pure (zero width.format sgn) : SailM (BitVec
      width.format.bits)) := by
  cases width <;> rfl

private theorem zeroOrRound_sail (width size : Width) (sgn : BitVec 1) (n : Int)
    (ok : outOfRange size n = false) (fpcr : BitVec 64) :
    (zeroOrRound (real := real) width size sgn n ok fpcr).sail =
      if eq_real (to_real n : real) 0 then FPZero sgn width.format.bits
      else FPRound__1 (to_real n : real) fpcr .FPRounding_ZERO width.format.bits := by
  by_cases hz : eq_real (to_real n : real) 0 = true
  · simp only [zeroOrRound, hz, ↓reduceDIte, ↓reduceIte, Effects.sail_pure, zero_sail]
  · simp only [zeroOrRound, hz, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have allowed : FPRounding_ZERO ≠ FPRounding_TIEAWAY := by intro h; cases h
    rw [round_explicit_mode_sail _ _ _ _ _ _ allowed]
    simp only [FPRound__1, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

def finite (width size : Width) (mode : FpRounding) (sgn : BitVec 1)
    (value : real) (fpcr : BitVec 64) : Effects (BitVec width.format.bits) :=
  let floor := round_down value
  let error := sub_real value (to_real floor)
  let rounded := if increment mode error floor then floor + 1 else floor
  if ok : outOfRange size rounded = false then do
    let result ← zeroOrRound width size sgn rounded ok fpcr
    if bne error 0 then Effects.signal .FPExc_Inexact fpcr
    pure result
  else invalid width size fpcr

def complete (width size : Width) (mode : FpRounding)
    (fpcr : BitVec 64) (input : FPType × BitVec 1 × real) : Effects (BitVec width.format.bits) :=
  if input.1 == .FPType_SNaN || (input.1 == .FPType_QNaN || input.1 == .FPType_Infinity) then
    invalid width size fpcr
  else if input.1 == .FPType_Zero then .pure (zero width.format input.2.1)
  else finite width size mode input.2.1 input.2.2 fpcr

def compute (width size : Width) (mode : FpRounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) : Effects (BitVec width.format.bits) :=
  entrySites.foldr Effects.bump <| do
    let alternate ← Effects.alternateFP
    let input ← unpackWithExceptions width.format op fpcr (!(alternate && _get_FPCRType_AH fpcr ==
      1#1))
    complete width size mode fpcr input

private def rawIncrement (rounding : FPRounding) (error : real)
    (int_result : Int) (round_up : Bool) : Bool :=
  match rounding with
  | .FPRounding_TIEEVEN =>
    ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1 (BitVec.join1
      [(integer_access
              int_result 0)])) == 1#1)))
  | .FPRounding_POSINF => (bne error (0))
  | .FPRounding_NEGINF => false
  | .FPRounding_ZERO => ((bne error (0)) && (int_result <b 0))
  | .FPRounding_TIEAWAY =>
    ((gt_real error (1/2)) || ((eq_real error (1/2)) && (int_result ≥b 0)))
  | _ => round_up

private def rawTail (width size : Width) (rounding : FPRounding)
    (fpcr : BitVec 64) (input : FPType × BitVec 1 × real) (round_up : Bool) : SailM (BitVec
      width.format.bits) := do
  let intsize : Int := size.bits
  let result : BitVec width.format.bits := 0
  let E : Nat := if Sail.BitVec.length result == 32 then 8 else 11
  let F : Int := (Sail.BitVec.length result) -i (E +i 1)
  let fptype := input.1
  let sign := input.2.1
  let value_name := input.2.2
  if (((BEq.beq fptype FPType_SNaN) || ((BEq.beq fptype FPType_QNaN) || (BEq.beq fptype
           FPType_Infinity))) : Bool)
  then
    (do
      let result : (BitVec width.format.bits) :=
        if (((Sail.BitVec.length result) == 32) : Bool)
        then
          (let exp : Int := (126 +i intsize)
          (Sail.BitVec.castWidth ((1#1 +++ (integer_subrange exp (E -i 1) 0)) +++ (Zeros
              (n := (Sail.Int.toNatChecked (F)))))))
        else
          (let exp : Int := (1022 +i intsize)
          (Sail.BitVec.castWidth ((1#1 +++ (integer_subrange exp (E -i 1) 0)) +++ (Zeros
              (n := (Sail.Int.toNatChecked (F)))))))
      (FPProcessException FPExc_InvalidOp fpcr)
      (pure (result)))
  else
    (do
      if ((BEq.beq fptype FPType_Zero) : Bool)
      then
        (do
          ((Sail.BitVec.castWidth ) <$> (FPZero sign (Sail.BitVec.length result))))
      else
        (do
          let int_result : Int := (round_down value_name)
          let error : real := (sub_real value_name (to_real int_result))
          let round_up := rawIncrement rounding error int_result round_up
          let int_result : Int :=
            if (round_up : Bool)
            then (int_result +i 1)
            else int_result
          let int_result : Int := int_result
          let overflow : Bool :=
            ((int_result >b ((2 ^i (intsize -i 1)) -i 1)) || (int_result <b ((Neg.neg 1) *i (2 ^i
              (intsize -i 1)))))
          let (error, result) ← (( do
            if (overflow : Bool)
            then
              (do
                let result : (BitVec width.format.bits) :=
                  if (((Sail.BitVec.length result) == 32) : Bool)
                  then
                    (let exp : Int := (126 +i intsize)
                    (Sail.BitVec.castWidth ((1#1 +++ (integer_subrange exp (E -i 1) 0)) +++ (Zeros
                        (n := (Sail.Int.toNatChecked (F)))))))
                  else
                    (let exp : Int := (1022 +i intsize)
                    (Sail.BitVec.castWidth ((1#1 +++ (integer_subrange exp (E -i 1) 0)) +++ (Zeros
                        (n := (Sail.Int.toNatChecked (F)))))))
                (FPProcessException FPExc_InvalidOp fpcr)
                let error : real := (0)
                (pure ((error, result))))
            else
              (do
                let real_result : real := (to_real int_result)
                let result ← (( do
                  if ((eq_real real_result (0)) : Bool)
                  then
                    (do
                      ((Sail.BitVec.castWidth ) <$> (FPZero sign (Sail.BitVec.length result))))
                  else
                    (do
                      ((Sail.BitVec.castWidth ) <$> (FPRound__1 real_result fpcr FPRounding_ZERO
                        (Sail.BitVec.length result)))) ) : SailM (BitVec width.format.bits) )
                (pure ((error, result)))) ) : SailM (real × (BitVec width.format.bits)) )
          if ((bne error (0)) : Bool)
          then
            (do
              (FPProcessException FPExc_Inexact fpcr))
          else (pure (()))
          (pure (result))))

private def rawModel (width size : Width) (rounding : FPRounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) : SailM (BitVec width.format.bits) := do
  let intsize : Int := size.bits
  let error ← (( do (undefined_real_at (← occLabel 1105) ()) ) : SailM real )
  let fptype ← (( do (undefined_FPType (← occLabel 1106) ()) ) : SailM FPType )
  let int_result ← (( do (undefined_int_at (← occLabel 1107) ()) ) : SailM Int )
  let overflow ← (( do (undefined_bool_at (← occLabel 1108) ()) ) : SailM Bool )
  let real_result ← (( do (undefined_real_at (← occLabel 1109) ()) ) : SailM real )
  let sign ← (( do (undefined_bitvector_at (← occLabel 1110) 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real_at (← occLabel 1111) ()) ) : SailM real )
  ArmFull.assert (bne rounding FPRounding_ODD) "sail-inputs/03-v8_base.sail:17546.37-17546.38"
  ArmFull.assert (((Sail.BitVec.length op) == 32) || ((Sail.BitVec.length op) == 64))
    "sail-inputs/03-v8_base.sail:17547.30-17547.31"
  ArmFull.assert ((intsize == 32) || (intsize == 64))
    "sail-inputs/03-v8_base.sail:17548.40-17548.41"
  let exp ← (( do (undefined_int_at (← occLabel 1112) ()) ) : SailM Int )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1113)
      (Sail.BitVec.length op))) ) : SailM (BitVec width.format.bits) )
  let round_up ← (( do (undefined_bool_at (← occLabel 1114) ()) ) : SailM Bool )
  let E : Nat :=
    if (((Sail.BitVec.length result) == 32) : Bool)
    then 8
    else 11
  let F : Int := ((Sail.BitVec.length result) -i (E +i 1))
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
  rawTail width size rounding fpcr w__3 round_up

private theorem rawModel_eq (width size : Width) (mode : FpRounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) :
    FPRoundIntN (real := real) op fpcr mode.model (size.bits : Int) =
      rawModel (real := real) width size mode.model op fpcr := rfl

theorem increments (mode : FpRounding) (error : real) (floor : Int) (fallback : Bool) :
    (match mode.model with
    | .FPRounding_TIEEVEN => gt_real error (1/2) ||
        (eq_real error (1/2) && ((BitVec.setWidth 1 (BitVec.join1 [integer_access floor 0])) ==
          1#1))
    | .FPRounding_POSINF => bne error 0
    | .FPRounding_NEGINF => false
    | .FPRounding_ZERO => bne error 0 && floor <b 0
    | .FPRounding_TIEAWAY => gt_real error (1/2) || (eq_real error (1/2) && floor ≥b 0)
    | _ => fallback) = increment mode error floor := by
  cases mode <;> rfl

private theorem rawIncrement_eq (mode : FpRounding) (error : real) (floor : Int)
    (fallback : Bool) : rawIncrement mode.model error floor fallback = increment mode error floor :=
  increments mode error floor fallback

private theorem range_shape (size : Width) (n : Int) :
    ((n >b ((2 ^i ((size.bits : Int) -i 1)) -i 1)) ||
      (n <b ((Neg.neg 1) *i (2 ^i ((size.bits : Int) -i 1))))) = outOfRange size n := by
  cases size <;> rfl

private theorem indefinite_shape (width size : Width) :
    (let E : Nat := if Sail.BitVec.length (0 : BitVec width.format.bits) == 32 then 8 else 11
     let F : Int := (Sail.BitVec.length (0 : BitVec width.format.bits)) -i (E +i 1)
     if Sail.BitVec.length (0 : BitVec width.format.bits) == 32 then
       (let exp : Int := 126 +i (size.bits : Int)
        Sail.BitVec.castWidth (1#1 +++ integer_subrange exp (E -i 1) 0 +++ Zeros (n :=
          Sail.Int.toNatChecked F)))
     else
       (let exp : Int := 1022 +i (size.bits : Int)
        Sail.BitVec.castWidth (1#1 +++ integer_subrange exp (E -i 1) 0 +++ Zeros (n :=
          Sail.Int.toNatChecked F)))) =
      indefinite width size := by
  cases width <;> cases size <;> rfl

private theorem bindIf {α β : Type} (condition : Prop) [Decidable condition]
    (yes no : SailM α) (tail : α → SailM β) :
    ((if condition then yes else no) >>= tail) =
      (if condition then yes >>= tail else no >>= tail) := by
  split <;> rfl

private theorem complete_sail (width size : Width) (mode : FpRounding)
    (fpcr : BitVec 64) (input : FPType × BitVec 1 × real) (fallback : Bool) :
    (complete width size mode fpcr input).sail = rawTail width size mode.model fpcr input fallback
      := by
  have validZero : (pure (zero width.format input.2.1) : SailM (BitVec width.format.bits)) =
      FPZero input.2.1 width.format.bits := (zero_sail width input.2.1).symm
  simp only [complete, Effects.sail_if, rawTail, map_eq_pure_bind, Sail.BitVec.castWidth_eq,
    bind_pure,
    rawIncrement_eq, range_shape, indefinite_shape, Effects.sail_pure, validZero, finite, invalid,
    bindIf, zeroOrRound_sail, Effects.sail_bind_effect, Effects.sail_signal, bind_assoc, pure_bind]
  split
  · rfl
  · split
    · rfl
    · generalize shared :
        (if increment mode (sub_real input.2.2 (to_real (round_down input.2.2))) (round_down
          input.2.2) then
          round_down input.2.2 + 1 else round_down input.2.2) = rounded
      have zeroError : bne (0 : real) 0 = false := by
        exact congrArg Bool.not ((Laws.beq_iff (0 : real) 0).mpr rfl)
      by_cases range : outOfRange size rounded = false
      · rw [dite_eq_left range, ite_eq_right (by simp [range])]
        simp only [Effects.sail_bind_effect, zeroOrRound_sail, bindIf, Sail.BitVec.length,
          Effects.sail_if, Effects.sail_signal, Effects.sail_pure]
        split <;> rfl
      · have overflow : outOfRange size rounded = true := Bool.eq_true_of_ne_false range
        rw [dite_eq_right range, ite_eq_left overflow]
        simp only [Effects.sail_bind_effect, Effects.sail_signal, zeroError, Bool.false_eq_true,
          ↓reduceIte]
        rfl

private def entryEffects {α : Type} (sites : List Nat) (tail : Effects α) : Effects α :=
  sites.foldr Effects.bump tail

private def entryModel {α : Type} (sites : List Nat) (tail : SailM α) : SailM α :=
  sites.foldr (fun site rest => do let _ ← occLabel site; rest) tail

private theorem entry_sail {α : Type} (sites : List Nat) (tail : Effects α) :
    (entryEffects sites tail).sail = entryModel sites tail.sail := by
  induction sites with
  | nil => rfl
  | cons site rest ih =>
    change (occLabel site >>= fun _ => (entryEffects rest tail).sail) =
      (occLabel site >>= fun _ => entryModel rest tail.sail)
    rw [ih]

theorem compute_sail (width size : Width) (mode : FpRounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) :
    (compute (real := real) width size mode op fpcr).sail =
      FPRoundIntN (real := real) op fpcr mode.model (size.bits : Int) := by
  rw [rawModel_eq]
  change (entryEffects entrySites _).sail = _
  rw [entry_sail]
  simp only [Effects.sail_bind_effect, Effects.sail_alternateFP, unpackWithExceptions_sail,
    rawModel, ← complete_sail, Effects.alternateModel, Sail.BitVec.length, map_eq_pure_bind,
    Sail.BitVec.castWidth_eq, bind_assoc, pure_bind, bind_pure, entryModel, entrySites, List.foldr]
  funext s
  have widthOK : ((width.format.bits == 32) || (width.format.bits == 64)) = true := by cases width
    <;> rfl
  have sizeOK : (((size.bits : Int) == 32) || ((size.bits : Int) == 64)) = true := by cases size
    <;> rfl
  have modeOK : bne mode.model .FPRounding_ODD = true := by cases mode <;> rfl
  simp only [ArmFull.assert, PreSail.assert, widthOK, sizeOK, modeOK, Bool.true_eq,
    ↓reduceIte, bind, Bind.bind, EStateM.bind, occLabel_run, undefined_FPType,
      PreSail.internal_pick_at,
    PreSail.undefined_bitvector_at, PreSail.undefined_bool_at, undefined_real_at,
      PreSail.undefined_int_at,
    PreSail.undefined_nat_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  generalize h : HaveAltFP () (bumpState 1114 (bumpState 1113 (bumpState 1112 (bumpState 1111
    (bumpState 1110 (bumpState 1109 (bumpState 1108 (bumpState 1107 (bumpState 1106 (bumpState 1105
    s)))))))))) = query
  cases query with
  | error e t => rfl
  | ok yes t =>
    cases yes
    · rfl
    · simp only [Bool.true_eq, ↓reduceIte, EStateM.bind, EStateM.pure]
      cases UsingAArch32 () t <;> rfl
end RI_N

namespace RI
variable {real : Type} [SailReal real] [SailReal.Laws real]

def nan (kind : FPType) : Bool := kind == .FPType_SNaN || kind == .FPType_QNaN

variable {real : Type} [SailReal real] [SailReal.Laws real]

private theorem int_le {a b : Int} (h : le (ofInt a : real) (ofInt b) = true) : a ≤ b := by
  by_cases order : a ≤ b
  · exact order
  · have reverse := ofInt_lt_of_lt (R := real) (show b < a by omega)
    have contradiction := not_le_iff_lt.mpr reverse
    rw [h] at contradiction
    cases contradiction

private theorem numerator_lower {x : real} (argument : BoundedRatio 1280 x) :
    le (ofInt (-((2 ^ 1280 : Nat) : Int)) : real) x = true := by
  let limit : Int := ((2 ^ 1280 : Nat) : Int)
  have den : 0 < (argument.denominator : Int) := by exact_mod_cast argument.positive
  have abs := argument.numerator_fits
  have lower : -limit ≤ argument.numerator := by
    dsimp only [limit]
    omega
  have nonpositive : -limit ≤ 0 := by omega
  have scale := Int.mul_le_mul_of_nonpos_left nonpositive (show 1 ≤ (argument.denominator : Int) by
    omega)
  have product : (argument.denominator : Int) * -limit ≤ argument.numerator := by
    rw [Int.mul_comm]
    exact Int.le_trans (by simpa only [Int.mul_one] using scale) lower
  apply mul_le_left_cancel (ofInt_lt_of_lt (R := real) den)
  have scaled : mul (ofInt (argument.denominator : Int)) x = ofInt argument.numerator :=
    (congrArg (mul (ofInt (argument.denominator : Int))) argument.represents.symm).trans
      (ratio_cancel _ _ den)
  rw [scaled, ← Laws.ofInt_mul]
  exact ofInt_le_of_le product

private theorem numerator_upper {x : real} (argument : BoundedRatio 1280 x) :
    le x (ofInt (((2 ^ 1281 : Nat) : Int)) : real) = true := by
  have den : 0 < (argument.denominator : Int) := by exact_mod_cast argument.positive
  have abs := argument.numerator_fits
  have grows : (2 : Nat)^1280 ≤ 2^1281 := Nat.pow_le_pow_right (by decide) (by decide)
  have upper : argument.numerator < ((2 ^ (1280 + 1) : Nat) : Int) := by omega
  rw [← argument.represents]
  exact le_of_lt (ratio_upper _ _ 1280 den upper)

theorem rounded_fits {x : real} (argument : BoundedRatio 1280 x) (up : Bool) :
    (if up then round_down x + 1 else round_down x).natAbs < (2 : Nat)^8192 := by
  have hi := int_le (Laws.le_trans _ _ _ (Laws.floor_le x) (numerator_upper argument))
  have lo := int_le (Laws.le_trans _ _ _ (numerator_lower argument) (le_of_lt
    (Laws.lt_floor_add_one x)))
  have grows : (2 : Nat)^1280 ≤ 2^1281 := Nat.pow_le_pow_right (by decide) (by decide)
  have bound : (if up then round_down x + 1 else round_down x).natAbs ≤ (2 : Nat)^1281 + 1 := by
    change (if up then floor x + 1 else floor x).natAbs ≤ (2 : Nat)^1281 + 1
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have step : (2 : Nat)^1281 + 1 < 2^1283 := by
    rw [show (1283 : Nat) = 1281 + 2 by decide, Nat.pow_add]
    have positive : 0 < (2 : Nat)^1281 := Nat.pow_pos (by decide)
    omega
  have wide : (2 : Nat)^1283 ≤ 2^8192 := Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt bound step) wide

theorem nan_kind (kind : FPType) (h : nan kind = true) : IsNaN kind := by
  cases kind <;> simp (config := {decide := true}) [nan, IsNaN] at *

theorem finite_kind (kind : FPType) (hn : ¬ nan kind = true)
    (hi : ¬ (kind == .FPType_Infinity) = true) : finiteType kind := by
  cases kind <;> simp (config := {decide := true}) [nan, finiteType] at *

def repack (fmt : Format) (sgn : BitVec 1) (n : Int)
    (fits : n.natAbs < (2 : Nat)^8192) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  let operand : real := to_real n
  if hz : eq_real operand 0 = true then .pure (zero fmt sgn)
  else
    let input : RoundInput operand :=
      ⟨fun h => hz ((Laws.beq_iff _ _).mpr h), ⟨BoundedRatio.integer n 8192 fits⟩⟩
    round fmt operand input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) .FPRounding_ZERO true

private theorem zero_sail (fmt : Format) (sgn : BitVec 1) :
    FPZero sgn fmt.bits = (pure (zero fmt sgn) : SailM (BitVec fmt.bits)) := by
  cases fmt <;> rfl

private theorem infinity_sail (fmt : Format) (sgn : BitVec 1) :
    FPInfinity sgn fmt.bits = (pure (infinity fmt sgn) : SailM (BitVec fmt.bits)) := by
  cases fmt <;> rfl

private theorem repack_sail (fmt : Format) (sgn : BitVec 1) (n : Int)
    (fits : n.natAbs < (2 : Nat)^8192) (fpcr : BitVec 64) :
    (repack (real := real) fmt sgn n fits fpcr).sail =
      if eq_real (to_real n : real) 0 then FPZero sgn fmt.bits
      else FPRound__1 (to_real n : real) fpcr .FPRounding_ZERO fmt.bits := by
  by_cases hz : eq_real (to_real n : real) 0 = true
  · simp only [repack, hz, ↓reduceDIte, ↓reduceIte, Effects.sail_pure, zero_sail]
  · simp only [repack, hz, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have allowed : FPRounding_ZERO ≠ FPRounding_TIEAWAY := by intro h; cases h
    rw [round_explicit_mode_sail _ _ _ _ _ _ allowed]
    simp only [FPRound__1, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

def finiteResult (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (fpcr : BitVec 64) (sgn : BitVec 1) (value : real) (fits : Nonempty (BoundedRatio 1280 value)) :
    Effects (BitVec fmt.bits) := .bump 1104 <| by
  let floor := round_down value
  let error := sub_real value (to_real floor)
  let up := RI_N.increment mode error floor
  let rounded := if up then floor + 1 else floor
  have roundedBound : rounded.natAbs < (2 : Nat)^8192 := by
    obtain ⟨bound⟩ := fits
    exact rounded_fits bound up
  exact do
    let result ← repack fmt sgn rounded roundedBound fpcr
    if bne error 0 && exactInexact then Effects.signal .FPExc_Inexact fpcr
    pure result

def complete (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (input : {p : FPType × BitVec 1 × real // checkedOperand (p.1, p.2.2)}) :
    Effects (BitVec fmt.bits) :=
  .bump 1103 <|
    let kind := input.val.1
    let sign := input.val.2.1
    let value := input.val.2.2
    if hn : nan kind = true then processNaN fmt op fpcr true kind (nan_kind kind hn)
    else if hi : (kind == .FPType_Infinity) = true then .pure (infinity fmt sign)
    else if (kind == .FPType_Zero) = true then .pure (zero fmt sign)
    else finiteResult fmt mode exactInexact fpcr sign value (input.property.1 (finite_kind kind hn
      hi))

def computeTail (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec fmt.bits) := do
  let input ← Effects.refineResult (unpackWithExceptions fmt op fpcr fpexc)
    (unpackWithExceptions_returns fmt op fpcr fpexc)
  complete fmt mode exactInexact op fpcr input

def compute (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  .bump 1097 (.bump 1098 (.bump 1099 (.bump 1100 (.bump 1101 (.bump 1102 <| do
    let alternate ← Effects.alternateFP
    computeTail fmt mode exactInexact op fpcr (!(alternate && _get_FPCRType_AH fpcr == 1#1)))))))

private def rawTail (fmt : Format) (rounding : FPRounding) (exact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (input : FPType × BitVec 1 × real) : SailM (BitVec
      fmt.bits) := do
  let fptype := input.1
  let sign := input.2.1
  let value_name := input.2.2
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1103)
      (Sail.BitVec.length op))) ) : SailM (BitVec fmt.bits) )
  if (((BEq.beq fptype FPType_SNaN) || (BEq.beq fptype FPType_QNaN)) : Bool)
  then
    (do
      (FPProcessNaN fptype op fpcr))
  else
    (do
      if ((BEq.beq fptype FPType_Infinity) : Bool)
      then
        (do
          ((Sail.BitVec.castWidth ) <$> (FPInfinity sign (Sail.BitVec.length result))))
      else
        (do
          if ((BEq.beq fptype FPType_Zero) : Bool)
          then
            (do
              ((Sail.BitVec.castWidth ) <$> (FPZero sign (Sail.BitVec.length result))))
          else
            (do
              let int_result : Int := (round_down value_name)
              let error : real := (sub_real value_name (to_real int_result))
              let round_up ← (( do (undefined_bool_at (← occLabel 1104) ()) ) : SailM Bool )
              let round_up : Bool :=
                match rounding with
                | .FPRounding_TIEEVEN =>
                  ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1
                    (BitVec.join1 [(integer_access
                            int_result 0)])) == 1#1)))
                | .FPRounding_POSINF => (bne error (0))
                | .FPRounding_NEGINF => false
                | .FPRounding_ZERO => ((bne error (0)) && (int_result <b 0))
                | .FPRounding_TIEAWAY =>
                  ((gt_real error (1/2)) || ((eq_real error (1/2)) && (int_result ≥b 0)))
                | _ => round_up
              let int_result : Int :=
                if (round_up : Bool)
                then (int_result +i 1)
                else int_result
              let int_result : Int := int_result
              let real_result : real := (to_real int_result)
              let result ← (( do
                if ((eq_real real_result (0)) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPZero sign (Sail.BitVec.length result))))
                else
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPRound__1 real_result fpcr FPRounding_ZERO
                      (Sail.BitVec.length result)))) ) : SailM (BitVec fmt.bits) )
              if (((bne error (0)) && exact) : Bool)
              then
                (do
                  (FPProcessException FPExc_Inexact fpcr))
              else (pure (()))
              (pure (result)))))

private def rawModel (fmt : Format) (rounding : FPRounding) (exact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) := do
  let error ← (( do (undefined_real_at (← occLabel 1097) ()) ) : SailM real )
  let fptype ← (( do (undefined_FPType (← occLabel 1098) ()) ) : SailM FPType )
  let int_result ← (( do (undefined_int_at (← occLabel 1099) ()) ) : SailM Int )
  let real_result ← (( do (undefined_real_at (← occLabel 1100) ()) ) : SailM real )
  let sign ← (( do (undefined_bitvector_at (← occLabel 1101) 1) ) : SailM (BitVec 1) )
  let value_name ← (( do (undefined_real_at (← occLabel 1102) ()) ) : SailM real )
  ArmFull.assert (bne rounding FPRounding_ODD) "sail-inputs/03-v8_base.sail:17483.37-17483.38"
  ArmFull.assert (((Sail.BitVec.length op) == 16) || (((Sail.BitVec.length op) == 32) ||
    ((Sail.BitVec.length
          op) == 64))) "sail-inputs/03-v8_base.sail:17484.41-17484.42"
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
  rawTail fmt rounding exact op fpcr w__3

private theorem rawModel_eq (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    FPRoundInt (real := real) op fpcr mode.model exactInexact =
      rawModel (real := real) fmt mode.model exactInexact op fpcr := rfl

private theorem complete_sail (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (input : {p : FPType × BitVec 1 × real // checkedOperand (p.1, p.2.2)}) :
    (complete fmt mode exactInexact op fpcr input).sail =
      rawTail fmt mode.model exactInexact op fpcr input.val := by
  funext s
  have nanRun (h : nan input.val.1 = true) :
      (processNaN fmt op fpcr true input.val.1 (nan_kind input.val.1 h)).sail =
        FPProcessNaN input.val.1 op fpcr := processNaN_sail _ _ _ _ _ _
  have z (sgn : BitVec 1) : (Effects.pure (zero fmt sgn)).sail = FPZero sgn fmt.bits :=
    (zero_sail fmt sgn).symm
  have inf (sgn : BitVec 1) : (Effects.pure (infinity fmt sgn)).sail = FPInfinity sgn fmt.bits :=
    (infinity_sail fmt sgn).symm
  by_cases hn : nan input.val.1 = true <;>
    by_cases hi : (input.val.1 == .FPType_Infinity) = true <;>
    by_cases hz : (input.val.1 == .FPType_Zero) = true
  all_goals
    have hnRaw := hn
    simp only [nan] at hnRaw
    simp only [complete, hn, hnRaw, hi, hz, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      ↓reduceDIte, rawTail,
      Effects.sail, finiteResult, Sail.BitVec.length, map_eq_pure_bind, Sail.BitVec.castWidth_eq,
      bind_assoc, pure_bind, bind_pure, RI_N.increments]
  all_goals
    simp only [nanRun, z, inf, repack_sail, Effects.sail_bind, Effects.sail_bind_effect,
      Effects.sail_if,
      Effects.sail_signal, Effects.sail_pure, RI_N.increments, Effects.sail,
      Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  all_goals
    first
    | exact congrFun (nanRun hn) _
    | exact congrFun (inf input.val.2.1) _
    | exact congrFun (z input.val.2.1) _
    | cases mode <;> rfl

private theorem computeTail_sail (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (computeTail (real := real) fmt mode exactInexact op fpcr fpexc).sail =
      (FPUnpack__1 (real := real) op fpcr fpexc >>= rawTail fmt mode.model exactInexact op fpcr) :=
        by
  unfold computeTail
  rw [Effects.sail_bind_effect, Effects.sail_refineResult_bind _ _ _ _
      (complete_sail fmt mode exactInexact op fpcr), unpackWithExceptions_sail]

theorem compute_sail (fmt : Format) (mode : FpRounding) (exactInexact : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (compute (real := real) fmt mode exactInexact op fpcr).sail =
      FPRoundInt (real := real) op fpcr mode.model exactInexact := by
  rw [rawModel_eq]
  have widthOK : ((fmt.bits == 16) || ((fmt.bits == 32) || (fmt.bits == 64))) = true := by cases
    fmt <;> rfl
  have modeOK : bne mode.model .FPRounding_ODD = true := by cases mode <;> rfl
  simp only [compute, Effects.sail, Effects.sail_bind_effect, Effects.sail_alternateFP,
    Effects.alternateModel, computeTail_sail, rawModel, Sail.BitVec.length, map_eq_pure_bind,
    Sail.BitVec.castWidth_eq, bind_assoc, pure_bind, bind_pure, ArmFull.assert, PreSail.assert,
    widthOK, modeOK, Bool.true_eq, ↓reduceIte]
  funext s
  simp only [Bind.bind, EStateM.bind, occLabel_run, undefined_FPType, PreSail.internal_pick_at,
    PreSail.undefined_bitvector_at, undefined_real_at, PreSail.undefined_int_at,
      PreSail.undefined_nat_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  generalize h : HaveAltFP ()
    (bumpState 1102 (bumpState 1101 (bumpState 1100 (bumpState 1099 (bumpState 1098 (bumpState 1097
      s)))))) = query
  cases query with
  | error e t => rfl
  | ok yes t =>
    cases yes
    · rfl
    · simp only [Bool.true_eq, ↓reduceIte, EStateM.bind, EStateM.pure]
      cases UsingAArch32 () t <;> rfl
end RI
end IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
