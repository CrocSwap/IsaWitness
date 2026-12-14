/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpBounds

/-!
# Scalar FP rounding (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPExc FPRounding FPType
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpRound
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

/-! ### Round/Defs -/
variable {real : Type} [SailReal real] [SailReal.Laws real]

def minimumExponent : Format → Int
  | .half => -14
  | .single => -126
  | .double => -1022

/-! ### Round -/
variable {real : Type} [SailReal real] [SailReal.Laws real]

def roundEarly (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : Early (BitVec fmt.bits) (BitVec
      fmt.bits) := do
  let N := fmt.bits
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Early.lift (Effects.sample 891 (Undef.bits
      (Sail.Int.toNatChecked (N))) trivial)))
      ) : Early (BitVec N) (BitVec N) )
  let _ ← (Early.lift (Effects.sample 892 Undef.int trivial) : Early (BitVec N) Int)
  let E : Int := (exponentBits fmt)
  let F : Int := (fractionBits fmt)
  let minimum_exp : Int := (minimumExponent fmt)
  let sign ← (( do (Early.lift (Effects.sample 893 (Undef.bits 1) trivial)) ) : Early (BitVec N)
    (BitVec 1)
    )
  let mantissa ← (( do (Early.lift (Effects.sample 894 (Undef.real : Undef real) trivial)) ) :
    Early (BitVec N) real )
  let sign : BitVec 1 := if lt_real op (0) then 1#1 else 0#1
  let (exponent, mantissa) := input.right 0
  let altfp ← (( do
    (pure ((← do
          (Early.lift Effects.alternateFP)) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) :
            Early (BitVec N)
    Bool )
  if ((((! altfp) && ((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16
    fpcr) == 1#1) && (N == 16)))) && (exponent <b minimum_exp)) : Bool)
  then
    (do
      Early.lift (Effects.markTinyRound fpexc)
      ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign) : Early (BitVec N) (BitVec N))))
  else
    (do
      let biased_exp_unconstrained : Int := ((exponent -i minimum_exp) +i 1)
      let int_mant_unconstrained : Int := (round_down (mult_real mantissa (real_power (2) F)))
      let error_unconstrained : real :=
        (sub_real (mult_real mantissa (real_power (2) F)) (to_real int_mant_unconstrained))
      let biased_exp : Int := (Max.max ((exponent -i minimum_exp) +i 1) 0)
      let mantissa : real :=
        if ((biased_exp == 0) : Bool)
        then (div_real mantissa (real_power (2) (minimum_exp -i exponent)))
        else mantissa
      let mantissa := mantissa
      let int_mant : Int := (round_down (mult_real mantissa (real_power (2) F)))
      let error : real := (sub_real (mult_real mantissa (real_power (2) F)) (to_real int_mant))
      let trapped_UF ← (( do
        if ((((_get_FPCRType_UFE fpcr) == 1#1) : Bool) : Bool)
        then
          (do
            if ((← do
                 let w__7 ← (( do (Early.lift (Effects.ask .streaming)) ) : Early (BitVec N) Bool )
                 (pure (((! w__7) : Bool)))) : Bool)
            then (pure true)
            else
              (do
                (Early.lift (Effects.ask .fullA64))))
        else (pure false) ) : Early (BitVec N) Bool )
      if ((((! altfp) && (biased_exp == 0)) && ((bne error (0)) || trapped_UF)) : Bool)
      then
        (do
          if (fpexc : Bool)
          then
            (do
              (Early.lift (Effects.signal FPExc_Underflow fpcr)))
          else (pure (())))
      else (pure (()))
      let round_up_unconstrained ← (( do (Early.lift (Effects.sample 895 Undef.bool trivial)) ) :
        Early (BitVec N) Bool )
      let round_up ← (( do (Early.lift (Effects.sample 896 Undef.bool trivial)) ) : Early (BitVec
        N) Bool )
      let overflow_to_inf ← (( do (Early.lift (Effects.sample 897 Undef.bool trivial)) ) : Early
        (BitVec N)
        Bool )
      let (overflow_to_inf, round_up) ← (( do
        if (altfp : Bool)
        then
          (do
            let (overflow_to_inf, round_up, round_up_unconstrained) : (Bool × Bool × Bool) :=
              match rounding with
              | .FPRounding_TIEEVEN =>
                (let round_up_unconstrained : Bool :=
                  ((gt_real error_unconstrained (1/2)) || ((eq_real error_unconstrained (1/2)) &&
                    ((BitVec.setWidth 1 (BitVec.join1 [(integer_access
                            int_mant_unconstrained 0)])) == 1#1)))
                let round_up : Bool :=
                  ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1
                    (BitVec.join1 [(integer_access
                            int_mant 0)])) == 1#1)))
                let overflow_to_inf : Bool := true
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_POSINF =>
                (let round_up_unconstrained : Bool :=
                  ((bne error_unconstrained (0)) && (sign == 0#1))
                let round_up : Bool := ((bne error (0)) && (sign == 0#1))
                let overflow_to_inf : Bool := (sign == 0#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_NEGINF =>
                (let round_up_unconstrained : Bool :=
                  ((bne error_unconstrained (0)) && (sign == 1#1))
                let round_up : Bool := ((bne error (0)) && (sign == 1#1))
                let overflow_to_inf : Bool := (sign == 1#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ZERO =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ODD =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | _ => (overflow_to_inf, round_up, round_up_unconstrained)
            let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
              if (round_up_unconstrained : Bool)
              then
                (let int_mant_unconstrained : Int := (int_mant_unconstrained +i 1)
                let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
                  if ((int_mant_unconstrained == (2 ^i (F +i 1))) : Bool)
                  then
                    (let biased_exp_unconstrained : Int := (biased_exp_unconstrained +i 1)
                    let int_mant_unconstrained : Int := (fdiv_int int_mant_unconstrained 2)
                    (biased_exp_unconstrained, int_mant_unconstrained))
                  else (biased_exp_unconstrained, int_mant_unconstrained)
                (biased_exp_unconstrained, int_mant_unconstrained))
              else (biased_exp_unconstrained, int_mant_unconstrained)
            let int_mant_unconstrained : Int := int_mant_unconstrained
            let biased_exp_unconstrained : Int := biased_exp_unconstrained
            if (((biased_exp_unconstrained <b 1) && (int_mant_unconstrained != 0)) : Bool)
            then
              (do
                if (((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16 fpcr)
                  == 1#1) && (N == 16))) : Bool)
                then
                  (do
                    if (fpexc : Bool)
                    then
                      (do
                        (Early.lift Effects.markUnderflow)
                        (Early.lift (Effects.signal FPExc_Inexact fpcr)))
                    else (pure (()))
                    let w__11 ← (( do ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign) : Early
                      (BitVec N) (BitVec N))) ) : Early (BitVec N) (BitVec N) )
                    Early.exit (w__11 : (BitVec N)))
                else
                  (do
                    if (((bne error (0)) || trapped_UF) : Bool)
                    then
                      (do
                        if (fpexc : Bool)
                        then
                          (do
                            (Early.lift (Effects.signal FPExc_Underflow fpcr)))
                        else (pure (())))
                    else (pure (()))))
            else (pure (()))
            (pure ((overflow_to_inf, round_up))))
        else
          (let (overflow_to_inf, round_up) : (Bool × Bool) :=
            match rounding with
            | .FPRounding_TIEEVEN =>
              (let round_up : Bool :=
                ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1
                  (BitVec.join1 [(integer_access
                          int_mant 0)])) == 1#1)))
              let overflow_to_inf : Bool := true
              (overflow_to_inf, round_up))
            | .FPRounding_POSINF =>
              (let round_up : Bool := ((bne error (0)) && (sign == 0#1))
              let overflow_to_inf : Bool := (sign == 0#1)
              (overflow_to_inf, round_up))
            | .FPRounding_NEGINF =>
              (let round_up : Bool := ((bne error (0)) && (sign == 1#1))
              let overflow_to_inf : Bool := (sign == 1#1)
              (overflow_to_inf, round_up))
            | .FPRounding_ZERO =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | .FPRounding_ODD =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | _ => (overflow_to_inf, round_up)
          (pure ((overflow_to_inf, round_up)))) ) : Early (BitVec N) (Bool × Bool) )
      let (biased_exp, int_mant) : (Int × Int) :=
        if (round_up : Bool)
        then
          (let int_mant : Int := (int_mant +i 1)
          let biased_exp : Int :=
            if ((int_mant == (2 ^i F)) : Bool)
            then 1
            else biased_exp
          let (biased_exp, int_mant) : (Int × Int) :=
            if ((int_mant == (2 ^i (F +i 1))) : Bool)
            then
              (let biased_exp : Int := (biased_exp +i 1)
              let int_mant : Int := (fdiv_int int_mant 2)
              (biased_exp, int_mant))
            else (biased_exp, int_mant)
          (biased_exp, int_mant))
        else (biased_exp, int_mant)
      let biased_exp : Int := biased_exp
      let int_mant : Int :=
        if (((bne error (0)) && (BEq.beq rounding FPRounding_ODD)) : Bool)
        then (integer_update_subrange int_mant 0 0 1#1)
        else int_mant
      let int_mant : Int := int_mant
      let (error, result) ← (( do
        if (((N != 16) || ((_get_FPCRType_AHP fpcr) == 0#1)) : Bool)
        then
          (do
            if ((biased_exp ≥b ((2 ^i E) -i 1)) : Bool)
            then
              (do
                let w__14 ← (( do
                  if (overflow_to_inf : Bool)
                  then
                    (do
                      ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt sign) : Early (BitVec N)
                        (BitVec N))))
                  else
                    (do
                      ((Sail.BitVec.castWidth ) <$> (pure (maxNormal fmt sign) : Early (BitVec N)
                        (BitVec N)))) ) : Early (BitVec N)
                  (BitVec N) )
                let result := (w__14 : (BitVec N))
                if (fpexc : Bool)
                then
                  (do
                    (Early.lift (Effects.signal FPExc_Overflow fpcr)))
                else (pure (()))
                let error : real := (1)
                (pure ((error, result))))
            else
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++
                    (integer_subrange
                        int_mant (F -i 1) 0)) +++ (Zeros
                      (n := (Sail.Int.toNatChecked ((N -i ((E +i F) +i 1))))))))
                (pure ((error, result)))))
        else
          (do
            if ((biased_exp ≥b (2 ^i E)) : Bool)
            then
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (sign +++ (Ones (n := (Sail.Int.toNatChecked ((N -i
                    1)))))))
                if (fpexc : Bool)
                then
                  (do
                    (Early.lift (Effects.signal FPExc_InvalidOp fpcr)))
                else (pure (()))
                let error : real := (0)
                (pure ((error, result))))
            else
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++
                    (integer_subrange
                        int_mant (F -i 1) 0)) +++ (Zeros
                      (n := (Sail.Int.toNatChecked ((N -i ((E +i F) +i 1))))))))
                (pure ((error, result))))) ) : Early (BitVec N) (real × (BitVec N)) )
      if ((bne error (0)) : Bool)
      then
        (do
          if (fpexc : Bool)
          then
            (do
              (Early.lift (Effects.signal FPExc_Inexact fpcr)))
          else (pure (())))
      else (pure (()))
      (pure (result)))

def round (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : Effects (BitVec fmt.bits) :=
  Early.close (roundEarly fmt op input fpcr rounding fpexc)

private def roundTrace (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : SailME (BitVec fmt.bits) (BitVec
      fmt.bits) := do
  let N := fmt.bits
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (liftM ((Effects.sample 891 (Undef.bits (Sail.Int.toNatChecked
      (N))) trivial).sail))) ) : SailME
      (BitVec N) (BitVec N) )
  let _ ← (liftM ((Effects.sample 892 Undef.int trivial).sail) : SailME (BitVec N) Int)
  let E : Int := (exponentBits fmt)
  let F : Int := (fractionBits fmt)
  let minimum_exp : Int := (minimumExponent fmt)
  let sign ← (( do (liftM ((Effects.sample 893 (Undef.bits 1) trivial).sail)) ) : SailME (BitVec N)
    (BitVec 1)
    )
  let mantissa ← (( do (liftM ((Effects.sample 894 (Undef.real : Undef real) trivial).sail)) ) :
    SailME (BitVec N) real )
  let sign : BitVec 1 := if lt_real op (0) then 1#1 else 0#1
  let (exponent, mantissa) := input.right 0
  let altfp ← (( do
    (pure ((← do
          (liftM ((Effects.alternateFP).sail))) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) :
            SailME (BitVec N)
    Bool )
  if ((((! altfp) && ((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16
    fpcr) == 1#1) && (N == 16)))) && (exponent <b minimum_exp)) : Bool)
  then
    (do
      liftM ((Effects.markTinyRound fpexc).sail)
      ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign) : SailME (BitVec N) (BitVec N))))
  else
    (do
      let biased_exp_unconstrained : Int := ((exponent -i minimum_exp) +i 1)
      let int_mant_unconstrained : Int := (round_down (mult_real mantissa (real_power (2) F)))
      let error_unconstrained : real :=
        (sub_real (mult_real mantissa (real_power (2) F)) (to_real int_mant_unconstrained))
      let biased_exp : Int := (Max.max ((exponent -i minimum_exp) +i 1) 0)
      let mantissa : real :=
        if ((biased_exp == 0) : Bool)
        then (div_real mantissa (real_power (2) (minimum_exp -i exponent)))
        else mantissa
      let mantissa := mantissa
      let int_mant : Int := (round_down (mult_real mantissa (real_power (2) F)))
      let error : real := (sub_real (mult_real mantissa (real_power (2) F)) (to_real int_mant))
      let trapped_UF ← (( do
        if ((((_get_FPCRType_UFE fpcr) == 1#1) : Bool) : Bool)
        then
          (do
            if ((← do
                 let w__7 ← (( do (liftM ((Effects.ask .streaming).sail)) ) : SailME (BitVec N)
                   Bool )
                 (pure (((! w__7) : Bool)))) : Bool)
            then (pure true)
            else
              (do
                (liftM ((Effects.ask .fullA64).sail))))
        else (pure false) ) : SailME (BitVec N) Bool )
      if ((((! altfp) && (biased_exp == 0)) && ((bne error (0)) || trapped_UF)) : Bool)
      then
        (do
          if (fpexc : Bool)
          then
            (do
              (liftM ((Effects.signal FPExc_Underflow fpcr).sail)))
          else (pure (())))
      else (pure (()))
      let round_up_unconstrained ← (( do (liftM ((Effects.sample 895 Undef.bool trivial).sail)) ) :
        SailME (BitVec N) Bool )
      let round_up ← (( do (liftM ((Effects.sample 896 Undef.bool trivial).sail)) ) : SailME
        (BitVec N) Bool )
      let overflow_to_inf ← (( do (liftM ((Effects.sample 897 Undef.bool trivial).sail)) ) : SailME
        (BitVec N)
        Bool )
      let (overflow_to_inf, round_up) ← (( do
        if (altfp : Bool)
        then
          (do
            let (overflow_to_inf, round_up, round_up_unconstrained) : (Bool × Bool × Bool) :=
              match rounding with
              | .FPRounding_TIEEVEN =>
                (let round_up_unconstrained : Bool :=
                  ((gt_real error_unconstrained (1/2)) || ((eq_real error_unconstrained (1/2)) &&
                    ((BitVec.setWidth 1 (BitVec.join1 [(integer_access
                            int_mant_unconstrained 0)])) == 1#1)))
                let round_up : Bool :=
                  ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1
                    (BitVec.join1 [(integer_access
                            int_mant 0)])) == 1#1)))
                let overflow_to_inf : Bool := true
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_POSINF =>
                (let round_up_unconstrained : Bool :=
                  ((bne error_unconstrained (0)) && (sign == 0#1))
                let round_up : Bool := ((bne error (0)) && (sign == 0#1))
                let overflow_to_inf : Bool := (sign == 0#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_NEGINF =>
                (let round_up_unconstrained : Bool :=
                  ((bne error_unconstrained (0)) && (sign == 1#1))
                let round_up : Bool := ((bne error (0)) && (sign == 1#1))
                let overflow_to_inf : Bool := (sign == 1#1)
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ZERO =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | .FPRounding_ODD =>
                (let round_up_unconstrained : Bool := false
                let round_up : Bool := false
                let overflow_to_inf : Bool := false
                (overflow_to_inf, round_up, round_up_unconstrained))
              | _ => (overflow_to_inf, round_up, round_up_unconstrained)
            let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
              if (round_up_unconstrained : Bool)
              then
                (let int_mant_unconstrained : Int := (int_mant_unconstrained +i 1)
                let (biased_exp_unconstrained, int_mant_unconstrained) : (Int × Int) :=
                  if ((int_mant_unconstrained == (2 ^i (F +i 1))) : Bool)
                  then
                    (let biased_exp_unconstrained : Int := (biased_exp_unconstrained +i 1)
                    let int_mant_unconstrained : Int := (fdiv_int int_mant_unconstrained 2)
                    (biased_exp_unconstrained, int_mant_unconstrained))
                  else (biased_exp_unconstrained, int_mant_unconstrained)
                (biased_exp_unconstrained, int_mant_unconstrained))
              else (biased_exp_unconstrained, int_mant_unconstrained)
            let int_mant_unconstrained : Int := int_mant_unconstrained
            let biased_exp_unconstrained : Int := biased_exp_unconstrained
            if (((biased_exp_unconstrained <b 1) && (int_mant_unconstrained != 0)) : Bool)
            then
              (do
                if (((((_get_FPCRType_FZ fpcr) == 1#1) && (N != 16)) || (((_get_FPCRType_FZ16 fpcr)
                  == 1#1) && (N == 16))) : Bool)
                then
                  (do
                    if (fpexc : Bool)
                    then
                      (do
                        (liftM ((Effects.markUnderflow).sail))
                        (liftM ((Effects.signal FPExc_Inexact fpcr).sail)))
                    else (pure (()))
                    let w__11 ← (( do ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign) : SailME
                      (BitVec N) (BitVec N))) ) : SailME (BitVec N) (BitVec N) )
                    SailME.throw (w__11 : (BitVec N)))
                else
                  (do
                    if (((bne error (0)) || trapped_UF) : Bool)
                    then
                      (do
                        if (fpexc : Bool)
                        then
                          (do
                            (liftM ((Effects.signal FPExc_Underflow fpcr).sail)))
                        else (pure (())))
                    else (pure (()))))
            else (pure (()))
            (pure ((overflow_to_inf, round_up))))
        else
          (let (overflow_to_inf, round_up) : (Bool × Bool) :=
            match rounding with
            | .FPRounding_TIEEVEN =>
              (let round_up : Bool :=
                ((gt_real error (1/2)) || ((eq_real error (1/2)) && ((BitVec.setWidth 1
                  (BitVec.join1 [(integer_access
                          int_mant 0)])) == 1#1)))
              let overflow_to_inf : Bool := true
              (overflow_to_inf, round_up))
            | .FPRounding_POSINF =>
              (let round_up : Bool := ((bne error (0)) && (sign == 0#1))
              let overflow_to_inf : Bool := (sign == 0#1)
              (overflow_to_inf, round_up))
            | .FPRounding_NEGINF =>
              (let round_up : Bool := ((bne error (0)) && (sign == 1#1))
              let overflow_to_inf : Bool := (sign == 1#1)
              (overflow_to_inf, round_up))
            | .FPRounding_ZERO =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | .FPRounding_ODD =>
              (let round_up : Bool := false
              let overflow_to_inf : Bool := false
              (overflow_to_inf, round_up))
            | _ => (overflow_to_inf, round_up)
          (pure ((overflow_to_inf, round_up)))) ) : SailME (BitVec N) (Bool × Bool) )
      let (biased_exp, int_mant) : (Int × Int) :=
        if (round_up : Bool)
        then
          (let int_mant : Int := (int_mant +i 1)
          let biased_exp : Int :=
            if ((int_mant == (2 ^i F)) : Bool)
            then 1
            else biased_exp
          let (biased_exp, int_mant) : (Int × Int) :=
            if ((int_mant == (2 ^i (F +i 1))) : Bool)
            then
              (let biased_exp : Int := (biased_exp +i 1)
              let int_mant : Int := (fdiv_int int_mant 2)
              (biased_exp, int_mant))
            else (biased_exp, int_mant)
          (biased_exp, int_mant))
        else (biased_exp, int_mant)
      let biased_exp : Int := biased_exp
      let int_mant : Int :=
        if (((bne error (0)) && (BEq.beq rounding FPRounding_ODD)) : Bool)
        then (integer_update_subrange int_mant 0 0 1#1)
        else int_mant
      let int_mant : Int := int_mant
      let (error, result) ← (( do
        if (((N != 16) || ((_get_FPCRType_AHP fpcr) == 0#1)) : Bool)
        then
          (do
            if ((biased_exp ≥b ((2 ^i E) -i 1)) : Bool)
            then
              (do
                let w__14 ← (( do
                  if (overflow_to_inf : Bool)
                  then
                    (do
                      ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt sign) : SailME (BitVec N)
                        (BitVec N))))
                  else
                    (do
                      ((Sail.BitVec.castWidth ) <$> (pure (maxNormal fmt sign) : SailME (BitVec N)
                        (BitVec N)))) ) : SailME (BitVec N)
                  (BitVec N) )
                let result := (w__14 : (BitVec N))
                if (fpexc : Bool)
                then
                  (do
                    (liftM ((Effects.signal FPExc_Overflow fpcr).sail)))
                else (pure (()))
                let error : real := (1)
                (pure ((error, result))))
            else
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++
                    (integer_subrange
                        int_mant (F -i 1) 0)) +++ (Zeros
                      (n := (Sail.Int.toNatChecked ((N -i ((E +i F) +i 1))))))))
                (pure ((error, result)))))
        else
          (do
            if ((biased_exp ≥b (2 ^i E)) : Bool)
            then
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (sign +++ (Ones (n := (Sail.Int.toNatChecked ((N -i
                    1)))))))
                if (fpexc : Bool)
                then
                  (do
                    (liftM ((Effects.signal FPExc_InvalidOp fpcr).sail)))
                else (pure (()))
                let error : real := (0)
                (pure ((error, result))))
            else
              (do
                let result : (BitVec N) :=
                  (Sail.BitVec.castWidth (((sign +++ (integer_subrange biased_exp (E -i 1) 0)) +++
                    (integer_subrange
                        int_mant (F -i 1) 0)) +++ (Zeros
                      (n := (Sail.Int.toNatChecked ((N -i ((E +i F) +i 1))))))))
                (pure ((error, result))))) ) : SailME (BitVec N) (real × (BitVec N)) )
      if ((bne error (0)) : Bool)
      then
        (do
          if (fpexc : Bool)
          then
            (do
              (liftM ((Effects.signal FPExc_Inexact fpcr).sail)))
          else (pure (())))
      else (pure (()))
      (pure (result)))

private theorem round_early_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) :
    (roundEarly fmt op input fpcr rounding fpexc).sail = roundTrace fmt op input fpcr rounding
      fpexc := by
  unfold roundEarly roundTrace
  simp only [Early.sail_bind, Early.sail_if, Early.sail_pure, Early.sail_map,
    Early.sail_lift, Early.sail_exit]
  rfl

private theorem fpZero_model (fmt : Format) (sign : BitVec 1) :
    FPZero sign fmt.bits = pure (zero fmt sign) :=
  funext (zero_run fmt sign)

private theorem fpInfinity_model (fmt : Format) (sign : BitVec 1) :
    FPInfinity sign fmt.bits = pure (infinity fmt sign) :=
  funext (infinity_run fmt sign)

private theorem fpMaxNormal_model (fmt : Format) (sign : BitVec 1) :
    FPMaxNormal sign fmt.bits = pure (maxNormal fmt sign) :=
  funext (maxNormal_run fmt sign)

private theorem roundingModeValid (mode : FPRounding) (h : mode ≠ .FPRounding_TIEAWAY) :
    bne mode .FPRounding_TIEAWAY = true := by
  cases mode <;> first | rfl | exact False.elim (h rfl)

private theorem alternative_rounding_lift {result : Type} (ah : Bool) :
    (do
      let alternate ← liftM Effects.alternateModel
      pure (alternate && ah) : SailME result Bool) =
    (do
      let alternate ← liftM (HaveAltFP ())
      if alternate then
        let a32 ← liftM (UsingAArch32 ())
        pure (!a32 && ah)
      else pure false : SailME result Bool) := by
  simp only [Effects.alternateModel, liftM_bind, bind_assoc]
  congr 1
  funext alternate
  cases alternate <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    liftM_pure, liftM_bind, pure_bind, bind_assoc, Bool.false_and]

private theorem tiny_round_lift {result value : Type} (fpexc : Bool)
    (rest : SailME result value) :
    (do liftM (tinyRoundModel fpexc); rest) =
    (do
      let a32 ← liftM (UsingAArch32 ())
      if a32 then
        let fpscr ← liftM (FPSCR_read__1 ())
        liftM (FPSCR_write (_update_FPSCR_Type_UFC fpscr 1#1))
        rest
      else
        if fpexc then
          let fpsr ← liftM (readReg Register.FPSR)
          liftM (writeReg Register.FPSR (Sail.BitVec.updateSubrange fpsr 3 3 1#1))
        rest) := by
  simp only [tinyRoundModel, liftM_bind, bind_assoc]
  congr 1
  funext a32
  cases a32 <;> cases fpexc <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      ufcModel, liftM_bind, liftM_pure, pure_bind, bind_assoc]

private theorem trace_bind_congr {result α β : Type} (m : SailME result α)
    {k l : α → SailME result β} (same : ∀ a, k a = l a) :
    (m >>= k) = (m >>= l) := congrArg (m >>= ·) (funext same)

private theorem trace_if_congr {α : Type} {p : Prop} [Decidable p]
    {a b c d : α} (yes : p → a = c) (no : ¬ p → b = d) :
    (if p then a else b) = (if p then c else d) := by
  by_cases choice : p
  · simpa only [ite_eq_left choice] using yes choice
  · simpa only [ite_eq_right choice] using no choice

private theorem magnitudeProjection (op : real) :
    (if lt_real op 0 then (neg_real op, (1#1 : BitVec 1)) else (op, 0#1)).1 =
      SailReal.abs op := by
  change _ = (if lt_real op 0 then neg_real op else op)
  split <;> rfl

private theorem signProjection (op : real) :
    (if lt_real op 0 then (neg_real op, (1#1 : BitVec 1)) else (op, 0#1)).2 =
      (if lt_real op 0 then 1#1 else 0#1) := by
  split <;> rfl

private theorem left_model (width : Nat) (op : real) (input : RoundInput op) :
    sailWhileFuelM (m := SailME (BitVec width)) 1048576
        (fun x => pure (lt_real x.2 1)) (0, SailReal.abs op)
        (fun x => pure (x.1 - 1, mult_real x.2 2)) =
      pure (input.left 0) :=
  input.model_left 0

private theorem pairEta {a b : Type} (p : a × b) : (p.1, p.2) = p := by
  cases p
  rfl

private theorem right_model (width : Nat) (op : real) (input : RoundInput op) :
    sailWhileFuelM (m := SailME (BitVec width)) 1048576
        (fun x => pure (gteq_real x.2 2)) (input.left 0)
        (fun x => pure (x.1 + 1, div_real x.2 2)) =
      pure (input.right 0) :=
  input.model_right 0

private theorem round_sail_half (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠
      .FPRounding_TIEAWAY) :
    (round .half op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc Format.half.bits := by
  rw [round, Early.sail_close, round_early_sail, FPRoundBase__1]
  apply congrArg SailME.run
  unfold roundTrace
  simp only [Effects.sail_alternateFP, alternative_rounding_lift,
    Effects.sail_markTinyRound, tiny_round_lift]
  have valid := roundingModeValid rounding allowed
  simp only [magnitudeProjection, signProjection, pairEta]
  rw [left_model Format.half.bits op input]
  simp only [pure_bind, right_model Format.half.bits op input]
  generalize input.right 0 = normalized
  simp (config := {decide := true}) only [Effects.sample, Effects.sail, Effects.sail_pure,
    estatem_pure_bind, estatem_bind_pure, Effects.sail_signal,
    Effects.sail_ask, Effects.sail_alternateFP,
      Effects.sail_markUnderflow, ControlQuery.model,
      ufcModel, Undef.run,
      fpZero_model .half, fpZero_model .single, fpZero_model .double,
      fpInfinity_model .half, fpInfinity_model .single, fpInfinity_model .double,
      fpMaxNormal_model .half, fpMaxNormal_model .single, fpMaxNormal_model .double,
      Format.bits, exponentBits, fractionBits, minimumExponent,
      ArmFull.assert, PreSail.assert, input.testNonzero, valid,
      magnitudeProjection, signProjection, pairEta,
      liftM_pure, liftM_bind, liftM_map, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  iterate 10 (apply trace_bind_congr; intro)
  apply trace_if_congr
  · intro _
    apply trace_bind_congr
    intro a32
    cases a32 <;> cases fpexc <;> rfl
  · intro _
    apply trace_bind_congr
    intro trapped
    apply trace_if_congr
    · intro _
      rfl
    · intro _
      rfl

private theorem round_sail_single (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠
      .FPRounding_TIEAWAY) :
    (round .single op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc Format.single.bits := by
  rw [round, Early.sail_close, round_early_sail, FPRoundBase__1]
  apply congrArg SailME.run
  unfold roundTrace
  simp only [Effects.sail_alternateFP, alternative_rounding_lift,
    Effects.sail_markTinyRound, tiny_round_lift]
  have valid := roundingModeValid rounding allowed
  simp only [magnitudeProjection, signProjection, pairEta]
  rw [left_model Format.single.bits op input]
  simp only [pure_bind, right_model Format.single.bits op input]
  generalize input.right 0 = normalized
  simp (config := {decide := true}) only [Effects.sample, Effects.sail, Effects.sail_pure,
    estatem_pure_bind, estatem_bind_pure, Effects.sail_signal,
    Effects.sail_ask, Effects.sail_alternateFP,
      Effects.sail_markUnderflow, ControlQuery.model,
      ufcModel, Undef.run,
      fpZero_model .half, fpZero_model .single, fpZero_model .double,
      fpInfinity_model .half, fpInfinity_model .single, fpInfinity_model .double,
      fpMaxNormal_model .half, fpMaxNormal_model .single, fpMaxNormal_model .double,
      Format.bits, exponentBits, fractionBits, minimumExponent,
      ArmFull.assert, PreSail.assert, input.testNonzero, valid,
      magnitudeProjection, signProjection, pairEta,
      liftM_pure, liftM_bind, liftM_map, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  iterate 10 (apply trace_bind_congr; intro)
  apply trace_if_congr
  · intro _
    apply trace_bind_congr
    intro a32
    cases a32 <;> cases fpexc <;> rfl
  · intro _
    apply trace_bind_congr
    intro trapped
    apply trace_if_congr
    · intro _
      rfl
    · intro _
      rfl

private theorem round_sail_double (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠
      .FPRounding_TIEAWAY) :
    (round .double op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc Format.double.bits := by
  rw [round, Early.sail_close, round_early_sail, FPRoundBase__1]
  apply congrArg SailME.run
  unfold roundTrace
  simp only [Effects.sail_alternateFP, alternative_rounding_lift,
    Effects.sail_markTinyRound, tiny_round_lift]
  have valid := roundingModeValid rounding allowed
  simp only [magnitudeProjection, signProjection, pairEta]
  rw [left_model Format.double.bits op input]
  simp only [pure_bind, right_model Format.double.bits op input]
  generalize input.right 0 = normalized
  simp (config := {decide := true}) only [Effects.sample, Effects.sail, Effects.sail_pure,
    estatem_pure_bind, estatem_bind_pure, Effects.sail_signal,
    Effects.sail_ask, Effects.sail_alternateFP,
      Effects.sail_markUnderflow, ControlQuery.model,
      ufcModel, Undef.run,
      fpZero_model .half, fpZero_model .single, fpZero_model .double,
      fpInfinity_model .half, fpInfinity_model .single, fpInfinity_model .double,
      fpMaxNormal_model .half, fpMaxNormal_model .single, fpMaxNormal_model .double,
      Format.bits, exponentBits, fractionBits, minimumExponent,
      ArmFull.assert, PreSail.assert, input.testNonzero, valid,
      magnitudeProjection, signProjection, pairEta,
      liftM_pure, liftM_bind, liftM_map, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  iterate 10 (apply trace_bind_congr; intro)
  apply trace_if_congr
  · intro _
    apply trace_bind_congr
    intro a32
    cases a32 <;> cases fpexc <;> rfl
  · intro _
    apply trace_bind_congr
    intro trapped
    apply trace_if_congr
    · intro _
      rfl
    · intro _
      rfl

theorem round_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠
      .FPRounding_TIEAWAY) :
    (round fmt op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc fmt.bits := by
  cases fmt
  · exact round_sail_half op input fpcr rounding fpexc allowed
  · exact round_sail_single op input fpcr rounding fpexc allowed
  · exact round_sail_double op input fpcr rounding fpexc allowed

theorem rounding_model (fpcr : BitVec 64) :
    FPRoundingMode fpcr = pure (rounding fpcr) :=
  funext (rounding_run fpcr)

theorem rounding_allowed (fpcr : BitVec 64) :
    rounding fpcr ≠ .FPRounding_TIEAWAY := by
  unfold rounding
  split <;> intro impossible <;> cases impossible

theorem round_explicit_mode_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (mode : FPRounding) (fpexc : Bool) (allowed : mode ≠ .FPRounding_TIEAWAY) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) mode fpexc).sail =
      FPRound__2 op fpcr mode fpexc fmt.bits := by
  rw [round_sail _ _ _ _ _ _ allowed]
  simp only [FPRound__2, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

theorem round_mode_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (fpexc : Bool) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (rounding fpcr) fpexc).sail =
      FPRound__2 op fpcr (rounding fpcr) fpexc fmt.bits :=
  round_explicit_mode_sail fmt op input fpcr (rounding fpcr) fpexc (rounding_allowed fpcr)

theorem round_default_mode_sail (fmt : Format) (op : real) (input : RoundInput op) (fpcr : BitVec
  64) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (rounding fpcr) true).sail =
      FPRound op fpcr fmt.bits := by
  rw [round_mode_sail]
  simp only [FPRound, FPRound__1, rounding_model, map_eq_pure_bind, Sail.BitVec.castWidth_eq,
    pure_bind, bind_pure]
end IsaWitness.ModelIface.Decode.FormsStep.FpRound
