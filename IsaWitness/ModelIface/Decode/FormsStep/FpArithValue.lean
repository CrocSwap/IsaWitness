/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds

/-!
# Scalar FP arithmetic bounds and `FPAdd`/`FPSub`/`FPMul`/`FPDiv`/`FPMulAdd` (`FormsStep`, D963)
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
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

/-! ### ArithmeticBounds -/
namespace RoundInput

variable {R : Type} [SailReal R] [Laws R]

private theorem checkedNonzero {x : R} (h : eq_real x 0 = false) : x ≠ (SailReal.zero : R) := by
  intro same
  have equal := (Laws.beq_iff x SailReal.zero).2 same
  change eq_real x 0 = true at equal
  rw [equal] at h
  cases h

private theorem productNonzero {x y : R} (left : x ≠ (SailReal.zero : R))
    (right : y ≠ (SailReal.zero : R)) : mul x y ≠ (SailReal.zero : R) := by
  intro h
  exact right (mul_cancel_left left (h.trans (mul_zero x).symm))

private theorem inverseNonzero {x : R} (h : x ≠ (SailReal.zero : R)) :
    inv x ≠ (SailReal.zero : R) := by
  intro eq
  have one := Laws.mul_inv x h
  rw [eq, mul_zero] at one
  exact Laws.zero_ne_one one

-- CORE: each arithmetic result is a bounded signed rational.
theorem add {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (add_real x y) 0 = false) : RoundInput (add_real x y) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.sum right).widen (by decide)⟩⟩

theorem sub {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (sub_real x y) 0 = false) : RoundInput (sub_real x y) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.sum right.negate).widen (by decide)⟩⟩

theorem mul {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (lx : x ≠ (SailReal.zero : R)) (ly : y ≠ (SailReal.zero : R)) : RoundInput (mult_real x y) :=
  ⟨productNonzero lx ly, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.multiply right).widen (by decide)⟩⟩

theorem div {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (lx : x ≠ (SailReal.zero : R)) (ly : y ≠ (SailReal.zero : R)) : RoundInput (div_real x y) :=
  ⟨productNonzero lx (inverseNonzero ly), by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.multiply (right.reciprocal ly)).widen (by decide)⟩⟩

theorem mulAdd {a x y : R} (ha : Nonempty (BoundedRatio 1280 a))
    (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (add_real a (mult_real x y)) 0 = false) :
    RoundInput (add_real a (mult_real x y)) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨addend⟩ := ha
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(addend.sum (left.multiply right)).widen (by decide)⟩⟩

end RoundInput

/-! ### Arithmetic -/
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem Arithmetic.fpTypePure : (Undef.model .«FPType»).Pure := by
  intro label s
  exact ⟨_, rfl⟩

open Arithmetic (fpTypePure)

theorem notTruth {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem falseOf {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem finiteKind (kind : FPType) (notNaN : ¬ IsNaN kind)
    (notInf : (kind == FPType_Infinity) ≠ true) : finiteType kind := by
  cases kind with
  | FPType_Zero => exact Or.inl rfl
  | FPType_Denormal => exact Or.inr (Or.inl rfl)
  | FPType_Nonzero => exact Or.inr (Or.inr rfl)
  | FPType_Infinity => exact False.elim (notInf rfl)
  | FPType_QNaN => exact False.elim (notNaN (Or.inr rfl))
  | FPType_SNaN => exact False.elim (notNaN (Or.inl rfl))

theorem notZeroKind {kind : FPType} (notZero : (kind == FPType_Zero) ≠ true) :
    kind ≠ FPType_Zero := by
  intro eq
  subst kind
  exact notZero rfl

theorem falseOrLeft {a b : Bool} (h : (a || b) ≠ true) : a ≠ true := by
  intro yes
  exact h (by rw [yes]; rfl)

theorem falseOrRight {a b : Bool} (h : (a || b) ≠ true) : b ≠ true := by
  intro yes
  exact h (by rw [yes, Bool.or_true])

private theorem signCases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have range := x.isLt
  have cases : x.toNat = 0 ∨ x.toNat = 1 := by omega
  exact cases.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

theorem noInfinitySame (a b : Bool) (signA signB : BitVec 1)
    (positive : ((a && signA == 0#1) || (b && signB == 0#1)) ≠ true)
    (negative : ((a && signA == 1#1) || (b && signB == 1#1)) ≠ true) :
    a ≠ true ∧ b ≠ true := by
  rcases signCases signA with h | h <;> subst signA <;>
    rcases signCases signB with h | h <;> subst signB <;>
      cases a <;> cases b <;> simp_all

theorem noInfinityOpposite (a b : Bool) (signA signB : BitVec 1)
    (positive : ((a && signA == 0#1) || (b && signB == 1#1)) ≠ true)
    (negative : ((a && signA == 1#1) || (b && signB == 0#1)) ≠ true) :
    a ≠ true ∧ b ≠ true := by
  rcases signCases signA with h | h <;> subst signA <;>
    rcases signCases signB with h | h <;> subst signB <;>
      cases a <;> cases b <;> simp_all

private theorem pure_sail {α : Type} (a : α) :
    (pure a : Effects α).sail = (pure a : SailM α) := rfl

private theorem sail_dif {α : Type} (p : Prop) [Decidable p]
    (yes : p → Effects α) (no : ¬ p → Effects α) :
    (if h : p then yes h else no h).sail = if h : p then (yes h).sail else (no h).sail := by
  split <;> simp_all only [dite_eq_left, dite_eq_right]

private theorem scalar_sampleKind (site : Nat) :
    (Effects.sample site (Undef.model .«FPType») fpTypeSafe).sail =
      (do let label ← occLabel site; undefined_FPType label ()) :=
  Effects.sail_sample site (Undef.model .«FPType») fpTypeSafe

private theorem sail_bind_congr {α β : Type} (m : SailM α) {f g : α → SailM β}
    (same : ∀ a, f a = g a) : (m >>= f) = (m >>= g) :=
  congrArg (m >>= ·) (funext same)

private theorem infinity_model (fmt : Format) (sign : BitVec 1) :
    FPInfinity sign fmt.bits = (pure (infinity fmt sign) : SailM _) :=
  funext (infinity_run fmt sign)

private theorem zero_model (fmt : Format) (sign : BitVec 1) :
    FPZero sign fmt.bits = (pure (zero fmt sign) : SailM _) :=
  funext (zero_run fmt sign)

private theorem alignEffectBind {α β : Type} (m : Effects α) (model : SailM α)
    {k : α → Effects β} {other : α → SailM β}
    (before : m.sail = model) (after : ∀ a, (k a).sail = other a) :
    (m >>= k).sail = (model >>= other) := by
  rw [Effects.sail_bind_effect, before, funext after]

private theorem alignRefinedBind {α β : Type} {p : α → Prop}
    (m : Effects α) (valid : m.Returns p) (model : SailM α)
    {k : {a : α // p a} → Effects β} {other : α → SailM β}
    (before : m.sail = model) (after : ∀ a, (k a).sail = other a.val) :
    (m.refineResult valid >>= k).sail = (model >>= other) := by
  rw [Effects.sail_bind_effect, Effects.sail_refineResult_bind m valid _ other after, before]

def fpAddPrefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 921 Undef.bool trivial) ) : Effects Bool )
  let inf1 ← (( do (Effects.sample 922 Undef.bool trivial) ) : Effects Bool )
  let inf2 ← (( do (Effects.sample 923 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 924 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let result_sign ← (( do (Effects.sample 925 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let result_value ← (( do (Effects.sample 926 (Undef.real : Undef real) trivial) ) : Effects real )
  let sign1 ← (( do (Effects.sample 927 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let sign2 ← (( do (Effects.sample 928 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let type1 ← (( do (Effects.sample 929 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let type2 ← (( do (Effects.sample 930 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let value1_name ← (( do (Effects.sample 931 (Undef.real : Undef real) trivial) ) : Effects real )
  let value2_name ← (( do (Effects.sample 932 (Undef.real : Undef real) trivial) ) : Effects real )
  let zero1 ← (( do (Effects.sample 933 Undef.bool trivial) ) : Effects Bool )
  let zero2 ← (( do (Effects.sample 934 Undef.bool trivial) ) : Effects Bool )
  next

private def fpAddPrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
  let done ← (( do (undefined_bool_at (← occLabel 921) ()) ) : SailM Bool )
  let inf1 ← (( do (undefined_bool_at (← occLabel 922) ()) ) : SailM Bool )
  let inf2 ← (( do (undefined_bool_at (← occLabel 923) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 924)
      (Sail.BitVec.length op2))) ) : SailM (BitVec fmt.bits) )
  let result_sign ← (( do (undefined_bitvector_at (← occLabel 925) 1) ) : SailM (BitVec 1) )
  let result_value ← (( do (undefined_real_at (← occLabel 926) ()) ) : SailM real )
  let sign1 ← (( do (undefined_bitvector_at (← occLabel 927) 1) ) : SailM (BitVec 1) )
  let sign2 ← (( do (undefined_bitvector_at (← occLabel 928) 1) ) : SailM (BitVec 1) )
  let type1 ← (( do (undefined_FPType (← occLabel 929) ()) ) : SailM FPType )
  let type2 ← (( do (undefined_FPType (← occLabel 930) ()) ) : SailM FPType )
  let value1_name ← (( do (undefined_real_at (← occLabel 931) ()) ) : SailM real )
  let value2_name ← (( do (undefined_real_at (← occLabel 932) ()) ) : SailM real )
  let zero1 ← (( do (undefined_bool_at (← occLabel 933) ()) ) : SailM Bool )
  let zero2 ← (( do (undefined_bool_at (← occLabel 934) ()) ) : SailM Bool )
  ArmFull.assert (((Sail.BitVec.length result) == 16) || (((Sail.BitVec.length result) == 32) ||
    ((Sail.BitVec.length
          result) == 64))) "sail-inputs/03-v8_base.sail:16276.41-16276.42"
  next

def fpAddBody (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec fmt.bits) := do
  let rounding : FPRounding := rounding fpcr
  let w__0_checked ← Effects.refineResult (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc)
  let w__0 := w__0_checked.val
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1_checked ← Effects.refineResult (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc)
  let w__1 := w__1_checked.val
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2_checked ← Effects.refineResult (processNaNs fmt type1 type2 op1 op2 fpcr fpexc)
    (processNaNs_returns fmt type1 type2 op1 op2 fpcr fpexc)
  let w__2 := w__2_checked.val
  let done := w__2.1
  let result := w__2.2
  if unfinished : (!done) = true
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) && (sign1 == (Complement.complement sign2))) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (Effects.signal FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if positiveInfinity : (((inf1 && (sign1 == 0#1)) || (inf2 && (sign2 == 0#1))) : Bool) =
              true
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 0#1) : Effects (BitVec
                  fmt.bits))))
            else
              (do
                if negativeInfinity : (((inf1 && (sign1 == 1#1)) || (inf2 && (sign2 == 1#1))) :
                  Bool) = true
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 1#1) : Effects (BitVec
                      fmt.bits))))
                else
                  (do
                    if (((zero1 && zero2) && (sign1 == sign2)) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign1) : Effects (BitVec
                          fmt.bits))))
                    else
                      (do
                        let result_value : real := (add_real value1_name value2_name)
                        if resultZero : eq_real result_value 0 = true
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (pure (zero fmt result_sign) : Effects
                              (BitVec fmt.bits))))
                        else
                          (do
                            have noNaNs := w__2_checked.property (notTruth unfinished)
                            have noInfinities := noInfinitySame inf1 inf2 sign1 sign2
                              positiveInfinity negativeInfinity
                            have finite1 := finiteKind type1 noNaNs.1 noInfinities.1
                            have finite2 := finiteKind type2 noNaNs.2 noInfinities.2
                            have roundInput :=
                              FpArithValue.RoundInput.add (w__0_checked.property.1 finite1)
                              (w__1_checked.property.1 finite2) (falseOf resultZero)
                            round fmt result_value roundInput (Sail.BitVec.updateSubrange fpcr 26
                              26 0#1) rounding fpexc))))) ) : Effects (BitVec fmt.bits) )
      if (fpexc : Bool)
      then
        (do
          (processDenorms fmt type1 type2 fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

private def fpAddBodyModel (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : SailM (BitVec fmt.bits) := do
  let rounding ← (( do (FPRoundingMode fpcr) ) : SailM FPRounding )
  let w__0 ← (( do (FPUnpack__1 op1 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1 ← (( do (FPUnpack__1 op2 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2 ← (( do (FPProcessNaNs__1 type1 type2 op1 op2 fpcr fpexc) ) : SailM
    (Bool × (BitVec fmt.bits)) )
  let done := w__2.1
  let result := w__2.2
  if ((! done) : Bool)
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) && (sign1 == (Complement.complement sign2))) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (FPProcessException FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if (((inf1 && (sign1 == 0#1)) || (inf2 && (sign2 == 0#1))) : Bool)
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (FPInfinity 0#1 fmt.bits)))
            else
              (do
                if (((inf1 && (sign1 == 1#1)) || (inf2 && (sign2 == 1#1))) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPInfinity 1#1 fmt.bits)))
                else
                  (do
                    if (((zero1 && zero2) && (sign1 == sign2)) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (FPZero sign1 fmt.bits)))
                    else
                      (do
                        let result_value : real := (add_real value1_name value2_name)
                        if ((eq_real result_value (0)) : Bool)
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (FPZero result_sign
                              fmt.bits)))
                        else
                          (do
                            ((Sail.BitVec.castWidth ) <$> (FPRound__2 result_value fpcr rounding
                              fpexc fmt.bits))))))) ) : SailM (BitVec fmt.bits) )
      if (fpexc : Bool)
      then
        (do
          (FPProcessDenorms type1 type2 fmt.bits fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

def fpAdd (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec fmt.bits) :=
  fpAddPrefix fmt (fpAddBody fmt op1 op2 fpcr fpexc)

private theorem fpAddSource (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    FPAdd__1 (real := real) op1 op2 fpcr fpexc =
      fpAddPrefixModel fmt op2 (fpAddBodyModel fmt op1 op2 fpcr fpexc) := rfl

private theorem fpAddPrefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    (fpAddPrefix fmt next).sail = fpAddPrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {decide := true}) only [fpAddPrefix, fpAddPrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sample, Effects.sail,
        Effects.sail_pure, estatem_pure_bind, estatem_bind_pure, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl

def fpSubPrefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 1128 Undef.bool trivial) ) : Effects Bool )
  let inf1 ← (( do (Effects.sample 1129 Undef.bool trivial) ) : Effects Bool )
  let inf2 ← (( do (Effects.sample 1130 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 1131 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let result_sign ← (( do (Effects.sample 1132 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let result_value ← (( do (Effects.sample 1133 (Undef.real : Undef real) trivial) ) : Effects real
    )
  let sign1 ← (( do (Effects.sample 1134 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let sign2 ← (( do (Effects.sample 1135 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let type1 ← (( do (Effects.sample 1136 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let type2 ← (( do (Effects.sample 1137 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let value1_name ← (( do (Effects.sample 1138 (Undef.real : Undef real) trivial) ) : Effects real )
  let value2_name ← (( do (Effects.sample 1139 (Undef.real : Undef real) trivial) ) : Effects real )
  let zero1 ← (( do (Effects.sample 1140 Undef.bool trivial) ) : Effects Bool )
  let zero2 ← (( do (Effects.sample 1141 Undef.bool trivial) ) : Effects Bool )
  next

private def fpSubPrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
  let done ← (( do (undefined_bool_at (← occLabel 1128) ()) ) : SailM Bool )
  let inf1 ← (( do (undefined_bool_at (← occLabel 1129) ()) ) : SailM Bool )
  let inf2 ← (( do (undefined_bool_at (← occLabel 1130) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1131)
      (Sail.BitVec.length op2))) ) : SailM (BitVec fmt.bits) )
  let result_sign ← (( do (undefined_bitvector_at (← occLabel 1132) 1) ) : SailM (BitVec 1) )
  let result_value ← (( do (undefined_real_at (← occLabel 1133) ()) ) : SailM real )
  let sign1 ← (( do (undefined_bitvector_at (← occLabel 1134) 1) ) : SailM (BitVec 1) )
  let sign2 ← (( do (undefined_bitvector_at (← occLabel 1135) 1) ) : SailM (BitVec 1) )
  let type1 ← (( do (undefined_FPType (← occLabel 1136) ()) ) : SailM FPType )
  let type2 ← (( do (undefined_FPType (← occLabel 1137) ()) ) : SailM FPType )
  let value1_name ← (( do (undefined_real_at (← occLabel 1138) ()) ) : SailM real )
  let value2_name ← (( do (undefined_real_at (← occLabel 1139) ()) ) : SailM real )
  let zero1 ← (( do (undefined_bool_at (← occLabel 1140) ()) ) : SailM Bool )
  let zero2 ← (( do (undefined_bool_at (← occLabel 1141) ()) ) : SailM Bool )
  ArmFull.assert (((Sail.BitVec.length result) == 16) || (((Sail.BitVec.length result) == 32) ||
    ((Sail.BitVec.length
          result) == 64))) "sail-inputs/03-v8_base.sail:17783.41-17783.42"
  next

def fpSubBody (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec fmt.bits) := do
  let rounding : FPRounding := rounding fpcr
  let w__0_checked ← Effects.refineResult (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc)
  let w__0 := w__0_checked.val
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1_checked ← Effects.refineResult (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc)
  let w__1 := w__1_checked.val
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2_checked ← Effects.refineResult (processNaNs fmt type1 type2 op1 op2 fpcr fpexc)
    (processNaNs_returns fmt type1 type2 op1 op2 fpcr fpexc)
  let w__2 := w__2_checked.val
  let done := w__2.1
  let result := w__2.2
  if unfinished : (!done) = true
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) && (sign1 == sign2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (Effects.signal FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if positiveInfinity : (((inf1 && (sign1 == 0#1)) || (inf2 && (sign2 == 1#1))) : Bool) =
              true
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 0#1) : Effects (BitVec
                  fmt.bits))))
            else
              (do
                if negativeInfinity : (((inf1 && (sign1 == 1#1)) || (inf2 && (sign2 == 0#1))) :
                  Bool) = true
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 1#1) : Effects (BitVec
                      fmt.bits))))
                else
                  (do
                    if (((zero1 && zero2) && (sign1 == (Complement.complement sign2))) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (pure (zero fmt sign1) : Effects (BitVec
                          fmt.bits))))
                    else
                      (do
                        let result_value : real := (sub_real value1_name value2_name)
                        if resultZero : eq_real result_value 0 = true
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (pure (zero fmt result_sign) : Effects
                              (BitVec fmt.bits))))
                        else
                          (do
                            have noNaNs := w__2_checked.property (notTruth unfinished)
                            have noInfinities := noInfinityOpposite inf1 inf2 sign1 sign2
                              positiveInfinity negativeInfinity
                            have finite1 := finiteKind type1 noNaNs.1 noInfinities.1
                            have finite2 := finiteKind type2 noNaNs.2 noInfinities.2
                            have roundInput :=
                              FpArithValue.RoundInput.sub (w__0_checked.property.1 finite1)
                              (w__1_checked.property.1 finite2) (falseOf resultZero)
                            round fmt result_value roundInput (Sail.BitVec.updateSubrange fpcr 26
                              26 0#1) rounding fpexc))))) ) : Effects (BitVec fmt.bits) )
      if (fpexc : Bool)
      then
        (do
          (processDenorms fmt type1 type2 fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

private def fpSubBodyModel (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : SailM (BitVec fmt.bits) := do
  let rounding ← (( do (FPRoundingMode fpcr) ) : SailM FPRounding )
  let w__0 ← (( do (FPUnpack__1 op1 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1 ← (( do (FPUnpack__1 op2 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2 ← (( do (FPProcessNaNs__1 type1 type2 op1 op2 fpcr fpexc) ) : SailM
    (Bool × (BitVec fmt.bits)) )
  let done := w__2.1
  let result := w__2.2
  if ((! done) : Bool)
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) && (sign1 == sign2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (FPProcessException FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if (((inf1 && (sign1 == 0#1)) || (inf2 && (sign2 == 1#1))) : Bool)
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (FPInfinity 0#1 fmt.bits)))
            else
              (do
                if (((inf1 && (sign1 == 1#1)) || (inf2 && (sign2 == 0#1))) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPInfinity 1#1 fmt.bits)))
                else
                  (do
                    if (((zero1 && zero2) && (sign1 == (Complement.complement sign2))) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (FPZero sign1 fmt.bits)))
                    else
                      (do
                        let result_value : real := (sub_real value1_name value2_name)
                        if ((eq_real result_value (0)) : Bool)
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (FPZero result_sign
                              fmt.bits)))
                        else
                          (do
                            ((Sail.BitVec.castWidth ) <$> (FPRound__2 result_value fpcr rounding
                              fpexc fmt.bits))))))) ) : SailM (BitVec fmt.bits) )
      if (fpexc : Bool)
      then
        (do
          (FPProcessDenorms type1 type2 fmt.bits fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

def fpSub (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec fmt.bits) :=
  fpSubPrefix fmt (fpSubBody fmt op1 op2 fpcr fpexc)

private theorem fpSubSource (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    FPSub__1 (real := real) op1 op2 fpcr fpexc =
      fpSubPrefixModel fmt op2 (fpSubBodyModel fmt op1 op2 fpcr fpexc) := rfl

private theorem fpSubPrefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    (fpSubPrefix fmt next).sail = fpSubPrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {decide := true}) only [fpSubPrefix, fpSubPrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sample, Effects.sail,
        Effects.sail_pure, estatem_pure_bind, estatem_bind_pure, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl

def fpMulPrefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 1013 Undef.bool trivial) ) : Effects Bool )
  let inf1 ← (( do (Effects.sample 1014 Undef.bool trivial) ) : Effects Bool )
  let inf2 ← (( do (Effects.sample 1015 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 1016 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let sign1 ← (( do (Effects.sample 1017 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let sign2 ← (( do (Effects.sample 1018 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let type1 ← (( do (Effects.sample 1019 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let type2 ← (( do (Effects.sample 1020 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let value1_name ← (( do (Effects.sample 1021 (Undef.real : Undef real) trivial) ) : Effects real )
  let value2_name ← (( do (Effects.sample 1022 (Undef.real : Undef real) trivial) ) : Effects real )
  let zero1 ← (( do (Effects.sample 1023 Undef.bool trivial) ) : Effects Bool )
  let zero2 ← (( do (Effects.sample 1024 Undef.bool trivial) ) : Effects Bool )
  next

private def fpMulPrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
  let done ← (( do (undefined_bool_at (← occLabel 1013) ()) ) : SailM Bool )
  let inf1 ← (( do (undefined_bool_at (← occLabel 1014) ()) ) : SailM Bool )
  let inf2 ← (( do (undefined_bool_at (← occLabel 1015) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1016)
      (Sail.BitVec.length op2))) ) : SailM (BitVec fmt.bits) )
  let sign1 ← (( do (undefined_bitvector_at (← occLabel 1017) 1) ) : SailM (BitVec 1) )
  let sign2 ← (( do (undefined_bitvector_at (← occLabel 1018) 1) ) : SailM (BitVec 1) )
  let type1 ← (( do (undefined_FPType (← occLabel 1019) ()) ) : SailM FPType )
  let type2 ← (( do (undefined_FPType (← occLabel 1020) ()) ) : SailM FPType )
  let value1_name ← (( do (undefined_real_at (← occLabel 1021) ()) ) : SailM real )
  let value2_name ← (( do (undefined_real_at (← occLabel 1022) ()) ) : SailM real )
  let zero1 ← (( do (undefined_bool_at (← occLabel 1023) ()) ) : SailM Bool )
  let zero2 ← (( do (undefined_bool_at (← occLabel 1024) ()) ) : SailM Bool )
  ArmFull.assert (((Sail.BitVec.length result) == 16) || (((Sail.BitVec.length result) == 32) ||
    ((Sail.BitVec.length
          result) == 64))) "sail-inputs/03-v8_base.sail:16837.41-16837.42"
  next

def fpMulBody (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) := do
  let w__0_checked ← Effects.refineResult (unpack fmt op1 fpcr)
    (unpack_returns fmt op1 fpcr)
  let w__0 := w__0_checked.val
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1_checked ← Effects.refineResult (unpack fmt op2 fpcr)
    (unpack_returns fmt op2 fpcr)
  let w__1 := w__1_checked.val
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2_checked ← Effects.refineResult (processNaNs fmt type1 type2 op1 op2 fpcr true)
    (processNaNs_returns fmt type1 type2 op1 op2 fpcr true)
  let w__2 := w__2_checked.val
  let done := w__2.1
  let result := w__2.2
  if unfinished : (!done) = true
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && zero2) || (zero1 && inf2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            (Effects.signal FPExc_InvalidOp fpcr)
            (pure (result)))
        else
          (do
            if infinityOperands : (inf1 || inf2) = true
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt (sign1 ^^^ sign2)) : Effects
                  (BitVec fmt.bits))))
            else
              (do
                if zeroOperands : (zero1 || zero2) = true
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (pure (zero fmt (sign1 ^^^ sign2)) : Effects
                      (BitVec fmt.bits))))
                else
                  (do
                    have noNaNs := w__2_checked.property (notTruth unfinished)
                    have finite1 := finiteKind type1 noNaNs.1 (falseOrLeft infinityOperands)
                    have finite2 := finiteKind type2 noNaNs.2 (falseOrRight infinityOperands)
                    have roundInput := FpArithValue.RoundInput.mul (w__0_checked.property.1 finite1)
                      (w__1_checked.property.1 finite2) (w__0_checked.property.2 finite1
                      (notZeroKind (falseOrLeft zeroOperands))) (w__1_checked.property.2 finite2
                      (notZeroKind (falseOrRight zeroOperands)))
                    round fmt (mult_real value1_name value2_name) roundInput
                      (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (rounding fpcr) true))) ) :
                      Effects (BitVec fmt.bits) )
      (processDenorms fmt type1 type2 fpcr)
      (pure (result)))
  else (pure (result))

private def fpMulBodyModel (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) := do
  let w__0 ← (( do (FPUnpack op1 fpcr) ) : SailM (FPType × (BitVec 1) × real) )
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1 ← (( do (FPUnpack op2 fpcr) ) : SailM (FPType × (BitVec 1) × real) )
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2 ← (( do (FPProcessNaNs type1 type2 op1 op2 fpcr) ) : SailM (Bool × (BitVec fmt.bits)) )
  let done := w__2.1
  let result := w__2.2
  if ((! done) : Bool)
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && zero2) || (zero1 && inf2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            (FPProcessException FPExc_InvalidOp fpcr)
            (pure (result)))
        else
          (do
            if ((inf1 || inf2) : Bool)
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (FPInfinity (sign1 ^^^ sign2)
                  fmt.bits)))
            else
              (do
                if ((zero1 || zero2) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPZero (sign1 ^^^ sign2)
                      fmt.bits)))
                else
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPRound (mult_real value1_name value2_name) fpcr
                      fmt.bits))))) ) : SailM (BitVec fmt.bits) )
      (FPProcessDenorms type1 type2 fmt.bits fpcr)
      (pure (result)))
  else (pure (result))

def fpMul (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  fpMulPrefix fmt (fpMulBody fmt op1 op2 fpcr)

private theorem fpMulSource (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    FPMul (real := real) op1 op2 fpcr =
      fpMulPrefixModel fmt op2 (fpMulBodyModel fmt op1 op2 fpcr) := rfl

private theorem fpMulPrefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    (fpMulPrefix fmt next).sail = fpMulPrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {decide := true}) only [fpMulPrefix, fpMulPrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sample, Effects.sail,
        Effects.sail_pure, estatem_pure_bind, estatem_bind_pure, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl

def fpDivPrefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 973 Undef.bool trivial) ) : Effects Bool )
  let inf1 ← (( do (Effects.sample 974 Undef.bool trivial) ) : Effects Bool )
  let inf2 ← (( do (Effects.sample 975 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 976 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let sign1 ← (( do (Effects.sample 977 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let sign2 ← (( do (Effects.sample 978 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let type1 ← (( do (Effects.sample 979 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let type2 ← (( do (Effects.sample 980 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let value1_name ← (( do (Effects.sample 981 (Undef.real : Undef real) trivial) ) : Effects real )
  let value2_name ← (( do (Effects.sample 982 (Undef.real : Undef real) trivial) ) : Effects real )
  let zero1 ← (( do (Effects.sample 983 Undef.bool trivial) ) : Effects Bool )
  let zero2 ← (( do (Effects.sample 984 Undef.bool trivial) ) : Effects Bool )
  next

private def fpDivPrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
  let done ← (( do (undefined_bool_at (← occLabel 973) ()) ) : SailM Bool )
  let inf1 ← (( do (undefined_bool_at (← occLabel 974) ()) ) : SailM Bool )
  let inf2 ← (( do (undefined_bool_at (← occLabel 975) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 976)
      (Sail.BitVec.length op2))) ) : SailM (BitVec fmt.bits) )
  let sign1 ← (( do (undefined_bitvector_at (← occLabel 977) 1) ) : SailM (BitVec 1) )
  let sign2 ← (( do (undefined_bitvector_at (← occLabel 978) 1) ) : SailM (BitVec 1) )
  let type1 ← (( do (undefined_FPType (← occLabel 979) ()) ) : SailM FPType )
  let type2 ← (( do (undefined_FPType (← occLabel 980) ()) ) : SailM FPType )
  let value1_name ← (( do (undefined_real_at (← occLabel 981) ()) ) : SailM real )
  let value2_name ← (( do (undefined_real_at (← occLabel 982) ()) ) : SailM real )
  let zero1 ← (( do (undefined_bool_at (← occLabel 983) ()) ) : SailM Bool )
  let zero2 ← (( do (undefined_bool_at (← occLabel 984) ()) ) : SailM Bool )
  ArmFull.assert (((Sail.BitVec.length result) == 16) || (((Sail.BitVec.length result) == 32) ||
    ((Sail.BitVec.length
          result) == 64))) "sail-inputs/03-v8_base.sail:16596.41-16596.42"
  next

def fpDivBody (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) := do
  let w__0_checked ← Effects.refineResult (unpack fmt op1 fpcr)
    (unpack_returns fmt op1 fpcr)
  let w__0 := w__0_checked.val
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1_checked ← Effects.refineResult (unpack fmt op2 fpcr)
    (unpack_returns fmt op2 fpcr)
  let w__1 := w__1_checked.val
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2_checked ← Effects.refineResult (processNaNs fmt type1 type2 op1 op2 fpcr true)
    (processNaNs_returns fmt type1 type2 op1 op2 fpcr true)
  let w__2 := w__2_checked.val
  let done := w__2.1
  let result := w__2.2
  if unfinished : (!done) = true
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) || (zero1 && zero2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            (Effects.signal FPExc_InvalidOp fpcr)
            (pure (result)))
        else
          (do
            if lhsInfOrRhsZero : (inf1 || zero2) = true
            then
              (do
                let w__4 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt (sign1 ^^^ sign2)) : Effects
                    (BitVec fmt.bits))) ) : Effects (BitVec fmt.bits) )
                let result := (w__4 : (BitVec fmt.bits))
                if ((! inf1) : Bool)
                then
                  (do
                    (Effects.signal FPExc_DivideByZero fpcr))
                else (pure (()))
                (pure (result)))
            else
              (do
                if lhsZeroOrRhsInf : (zero1 || inf2) = true
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (pure (zero fmt (sign1 ^^^ sign2)) : Effects
                      (BitVec fmt.bits))))
                else
                  (do
                    have noNaNs := w__2_checked.property (notTruth unfinished)
                    have finite1 := finiteKind type1 noNaNs.1 (falseOrLeft lhsInfOrRhsZero)
                    have finite2 := finiteKind type2 noNaNs.2 (falseOrRight lhsZeroOrRhsInf)
                    have roundInput := FpArithValue.RoundInput.div (w__0_checked.property.1 finite1)
                      (w__1_checked.property.1 finite2) (w__0_checked.property.2 finite1
                      (notZeroKind (falseOrLeft lhsZeroOrRhsInf))) (w__1_checked.property.2 finite2
                      (notZeroKind (falseOrRight lhsInfOrRhsZero)))
                    round fmt (div_real value1_name value2_name) roundInput
                      (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (rounding fpcr) true))) ) :
                      Effects (BitVec fmt.bits) )
      if ((! zero2) : Bool)
      then
        (do
          (processDenorms fmt type1 type2 fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

private def fpDivBodyModel (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) := do
  let w__0 ← (( do (FPUnpack op1 fpcr) ) : SailM (FPType × (BitVec 1) × real) )
  let type1 := w__0.1
  let sign1 := w__0.2.1
  let value1_name := w__0.2.2
  let w__1 ← (( do (FPUnpack op2 fpcr) ) : SailM (FPType × (BitVec 1) × real) )
  let type2 := w__1.1
  let sign2 := w__1.2.1
  let value2_name := w__1.2.2
  let w__2 ← (( do (FPProcessNaNs type1 type2 op1 op2 fpcr) ) : SailM (Bool × (BitVec fmt.bits)) )
  let done := w__2.1
  let result := w__2.2
  if ((! done) : Bool)
  then
    (do
      let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
      let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
      let zero1 : Bool := (BEq.beq type1 FPType_Zero)
      let zero2 : Bool := (BEq.beq type2 FPType_Zero)
      let result ← (( do
        if (((inf1 && inf2) || (zero1 && zero2)) : Bool)
        then
          (do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__3 : (BitVec fmt.bits))
            (FPProcessException FPExc_InvalidOp fpcr)
            (pure (result)))
        else
          (do
            if ((inf1 || zero2) : Bool)
            then
              (do
                let w__4 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (FPInfinity (sign1 ^^^ sign2)
                    fmt.bits)) ) : SailM (BitVec fmt.bits) )
                let result := (w__4 : (BitVec fmt.bits))
                if ((! inf1) : Bool)
                then
                  (do
                    (FPProcessException FPExc_DivideByZero fpcr))
                else (pure (()))
                (pure (result)))
            else
              (do
                if ((zero1 || inf2) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPZero (sign1 ^^^ sign2)
                      fmt.bits)))
                else
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPRound (div_real value1_name value2_name) fpcr
                      fmt.bits))))) ) : SailM (BitVec fmt.bits) )
      if ((! zero2) : Bool)
      then
        (do
          (FPProcessDenorms type1 type2 fmt.bits fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

def fpDiv (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  fpDivPrefix fmt (fpDivBody fmt op1 op2 fpcr)

private theorem fpDivSource (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    FPDiv (real := real) op1 op2 fpcr =
      fpDivPrefixModel fmt op2 (fpDivBodyModel fmt op1 op2 fpcr) := rfl

private theorem fpDivPrefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    (fpDivPrefix fmt next).sail = fpDivPrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {decide := true}) only [fpDivPrefix, fpDivPrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sample, Effects.sail,
        Effects.sail_pure, estatem_pure_bind, estatem_bind_pure, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl

def fpMulAddPrefix (fmt : Format) (next : Effects (BitVec fmt.bits)) :
    Effects (BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 1028 Undef.bool trivial) ) : Effects Bool )
  let infA ← (( do (Effects.sample 1029 Undef.bool trivial) ) : Effects Bool )
  let infP ← (( do (Effects.sample 1030 Undef.bool trivial) ) : Effects Bool )
  let invalidop ← (( do (Effects.sample 1031 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 1032 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let result_sign ← (( do (Effects.sample 1033 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let result_value ← (( do (Effects.sample 1034 (Undef.real : Undef real) trivial) ) : Effects real
    )
  let sign1 ← (( do (Effects.sample 1035 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let sign2 ← (( do (Effects.sample 1036 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let signA ← (( do (Effects.sample 1037 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let signP ← (( do (Effects.sample 1038 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let type1 ← (( do (Effects.sample 1039 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let type2 ← (( do (Effects.sample 1040 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let typeA ← (( do (Effects.sample 1041 (Undef.model .«FPType») fpTypePure) ) : Effects
    ModelGen.«FPType».ty )
  let value1_name ← (( do (Effects.sample 1042 (Undef.real : Undef real) trivial) ) : Effects real )
  let value2_name ← (( do (Effects.sample 1043 (Undef.real : Undef real) trivial) ) : Effects real )
  let valueA_name ← (( do (Effects.sample 1044 (Undef.real : Undef real) trivial) ) : Effects real )
  let zeroA ← (( do (Effects.sample 1045 Undef.bool trivial) ) : Effects Bool )
  let zeroP ← (( do (Effects.sample 1046 Undef.bool trivial) ) : Effects Bool )
  next

private def fpMulAddPrefixModel (fmt : Format) (op2 : BitVec fmt.bits)
    (next : SailM (BitVec fmt.bits)) : SailM (BitVec fmt.bits) := do
  let done ← (( do (undefined_bool_at (← occLabel 1028) ()) ) : SailM Bool )
  let infA ← (( do (undefined_bool_at (← occLabel 1029) ()) ) : SailM Bool )
  let infP ← (( do (undefined_bool_at (← occLabel 1030) ()) ) : SailM Bool )
  let invalidop ← (( do (undefined_bool_at (← occLabel 1031) ()) ) : SailM Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1032)
      (Sail.BitVec.length op2))) ) : SailM (BitVec fmt.bits) )
  let result_sign ← (( do (undefined_bitvector_at (← occLabel 1033) 1) ) : SailM (BitVec 1) )
  let result_value ← (( do (undefined_real_at (← occLabel 1034) ()) ) : SailM real )
  let sign1 ← (( do (undefined_bitvector_at (← occLabel 1035) 1) ) : SailM (BitVec 1) )
  let sign2 ← (( do (undefined_bitvector_at (← occLabel 1036) 1) ) : SailM (BitVec 1) )
  let signA ← (( do (undefined_bitvector_at (← occLabel 1037) 1) ) : SailM (BitVec 1) )
  let signP ← (( do (undefined_bitvector_at (← occLabel 1038) 1) ) : SailM (BitVec 1) )
  let type1 ← (( do (undefined_FPType (← occLabel 1039) ()) ) : SailM FPType )
  let type2 ← (( do (undefined_FPType (← occLabel 1040) ()) ) : SailM FPType )
  let typeA ← (( do (undefined_FPType (← occLabel 1041) ()) ) : SailM FPType )
  let value1_name ← (( do (undefined_real_at (← occLabel 1042) ()) ) : SailM real )
  let value2_name ← (( do (undefined_real_at (← occLabel 1043) ()) ) : SailM real )
  let valueA_name ← (( do (undefined_real_at (← occLabel 1044) ()) ) : SailM real )
  let zeroA ← (( do (undefined_bool_at (← occLabel 1045) ()) ) : SailM Bool )
  let zeroP ← (( do (undefined_bool_at (← occLabel 1046) ()) ) : SailM Bool )
  ArmFull.assert (((Sail.BitVec.length result) == 16) || (((Sail.BitVec.length result) == 32) ||
    ((Sail.BitVec.length
          result) == 64))) "sail-inputs/03-v8_base.sail:16958.41-16958.42"
  next

def fpMulAddBody (fmt : Format)
    (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec
      fmt.bits) := do
  let w__0_checked ← Effects.refineResult (unpackWithExceptions fmt addend fpcr fpexc)
    (unpackWithExceptions_returns fmt addend fpcr fpexc)
  let w__0 := w__0_checked.val
  let typeA := w__0.1
  let signA := w__0.2.1
  let valueA_name := w__0.2.2
  let w__1_checked ← Effects.refineResult (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc)
  let w__1 := w__1_checked.val
  let type1 := w__1.1
  let sign1 := w__1.2.1
  let value1_name := w__1.2.2
  let w__2_checked ← Effects.refineResult (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc)
  let w__2 := w__2_checked.val
  let type2 := w__2.1
  let sign2 := w__2.2.1
  let value2_name := w__2.2.2
  let rounding : FPRounding := rounding fpcr
  let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
  let zero1 : Bool := (BEq.beq type1 FPType_Zero)
  let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
  let zero2 : Bool := (BEq.beq type2 FPType_Zero)
  let w__3_checked ← Effects.refineResult (processNaNs3 fmt typeA type1 type2 addend op1 op2 fpcr
    fpexc)
    (processNaNs3_returns fmt typeA type1 type2 addend op1 op2 fpcr fpexc)
  let w__3 := w__3_checked.val
  let done := w__3.1
  let result := w__3.2
  let w__7 ← (( do
    (pure ((← do
          Effects.alternateFP) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : Effects Bool )
  let result ← (( do
    if ((! w__7) : Bool)
    then
      (do
        if (((BEq.beq typeA FPType_QNaN) && ((inf1 && zero2) || (zero1 && inf2))) : Bool)
        then
          (do
            let w__8 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__8 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (Effects.signal FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else (pure (result)))
    else (pure (result)) ) : Effects (BitVec fmt.bits) )
  if unfinished : (!done) = true
  then
    (do
      let infA : Bool := (BEq.beq typeA FPType_Infinity)
      let zeroA : Bool := (BEq.beq typeA FPType_Zero)
      let signP : (BitVec 1) := (sign1 ^^^ sign2)
      let infP : Bool := (inf1 || inf2)
      let zeroP : Bool := (zero1 || zero2)
      let invalidop : Bool :=
        (((inf1 && zero2) || (zero1 && inf2)) || ((infA && infP) && (signA != signP)))
      let result ← (( do
        if (invalidop : Bool)
        then
          (do
            let w__9 ← (( do
              ((Sail.BitVec.castWidth ) <$> (defaultNaN fmt fpcr)) ) : Effects (BitVec fmt.bits) )
            let result := (w__9 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (Effects.signal FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if positiveInfinity : (((infA && (signA == 0#1)) || (infP && (signP == 0#1))) : Bool) =
              true
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 0#1) : Effects (BitVec
                  fmt.bits))))
            else
              (do
                if negativeInfinity : (((infA && (signA == 1#1)) || (infP && (signP == 1#1))) :
                  Bool) = true
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (pure (infinity fmt 1#1) : Effects (BitVec
                      fmt.bits))))
                else
                  (do
                    if (((zeroA && zeroP) && (signA == signP)) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (pure (zero fmt signA) : Effects (BitVec
                          fmt.bits))))
                    else
                      (do
                        let result_value : real :=
                          (add_real valueA_name (mult_real value1_name value2_name))
                        if resultZero : eq_real result_value 0 = true
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (pure (zero fmt result_sign) : Effects
                              (BitVec fmt.bits))))
                        else
                          (do
                            have noNaNs := w__3_checked.property (notTruth unfinished)
                            have noInfinities := noInfinitySame infA infP signA signP
                              positiveInfinity negativeInfinity
                            have finiteA := finiteKind typeA noNaNs.1 noInfinities.1
                            have finite1 := finiteKind type1 noNaNs.2.1 (falseOrLeft noInfinities.2)
                            have finite2 := finiteKind type2 noNaNs.2.2 (falseOrRight
                              noInfinities.2)
                            have roundInput :=
                              FpArithValue.RoundInput.mulAdd (w__0_checked.property.1 finiteA)
                              (w__1_checked.property.1 finite1) (w__2_checked.property.1 finite2)
                              (falseOf resultZero)
                            round fmt result_value roundInput (Sail.BitVec.updateSubrange fpcr 26
                              26 0#1) rounding fpexc))))) ) : Effects (BitVec fmt.bits) )
      if (((! invalidop) && fpexc) : Bool)
      then
        (do
          (processDenorms3 fmt typeA type1 type2 fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

private def fpMulAddBodyModel (fmt : Format)
    (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : SailM (BitVec fmt.bits)
      := do
  let w__0 ← (( do (FPUnpack__1 addend fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let typeA := w__0.1
  let signA := w__0.2.1
  let valueA_name := w__0.2.2
  let w__1 ← (( do (FPUnpack__1 op1 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type1 := w__1.1
  let sign1 := w__1.2.1
  let value1_name := w__1.2.2
  let w__2 ← (( do (FPUnpack__1 op2 fpcr fpexc) ) : SailM (FPType × (BitVec 1) × real) )
  let type2 := w__2.1
  let sign2 := w__2.2.1
  let value2_name := w__2.2.2
  let rounding ← (( do (FPRoundingMode fpcr) ) : SailM FPRounding )
  let inf1 : Bool := (BEq.beq type1 FPType_Infinity)
  let zero1 : Bool := (BEq.beq type1 FPType_Zero)
  let inf2 : Bool := (BEq.beq type2 FPType_Infinity)
  let zero2 : Bool := (BEq.beq type2 FPType_Zero)
  let w__3 ← (( do (FPProcessNaNs3__1 typeA type1 type2 addend op1 op2 fpcr fpexc) ) : SailM
    (Bool × (BitVec fmt.bits)) )
  let done := w__3.1
  let result := w__3.2
  let w__7 ← (( do
    (pure ((← do
          if ((← do
               (HaveAltFP ())) : Bool)
          then
            (do
              let w__5 ← (( do (UsingAArch32 ()) ) : SailM Bool )
              (pure (((! w__5) : Bool))))
          else (pure false)) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : SailM Bool )
  let result ← (( do
    if ((! w__7) : Bool)
    then
      (do
        if (((BEq.beq typeA FPType_QNaN) && ((inf1 && zero2) || (zero1 && inf2))) : Bool)
        then
          (do
            let w__8 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__8 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (FPProcessException FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else (pure (result)))
    else (pure (result)) ) : SailM (BitVec fmt.bits) )
  if ((! done) : Bool)
  then
    (do
      let infA : Bool := (BEq.beq typeA FPType_Infinity)
      let zeroA : Bool := (BEq.beq typeA FPType_Zero)
      let signP : (BitVec 1) := (sign1 ^^^ sign2)
      let infP : Bool := (inf1 || inf2)
      let zeroP : Bool := (zero1 || zero2)
      let invalidop : Bool :=
        (((inf1 && zero2) || (zero1 && inf2)) || ((infA && infP) && (signA != signP)))
      let result ← (( do
        if (invalidop : Bool)
        then
          (do
            let w__9 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPDefaultNaN__1 fpcr fmt.bits)) ) :
              SailM (BitVec fmt.bits) )
            let result := (w__9 : (BitVec fmt.bits))
            if (fpexc : Bool)
            then
              (do
                (FPProcessException FPExc_InvalidOp fpcr))
            else (pure (()))
            (pure (result)))
        else
          (do
            if (((infA && (signA == 0#1)) || (infP && (signP == 0#1))) : Bool)
            then
              (do
                ((Sail.BitVec.castWidth ) <$> (FPInfinity 0#1 fmt.bits)))
            else
              (do
                if (((infA && (signA == 1#1)) || (infP && (signP == 1#1))) : Bool)
                then
                  (do
                    ((Sail.BitVec.castWidth ) <$> (FPInfinity 1#1 fmt.bits)))
                else
                  (do
                    if (((zeroA && zeroP) && (signA == signP)) : Bool)
                    then
                      (do
                        ((Sail.BitVec.castWidth ) <$> (FPZero signA fmt.bits)))
                    else
                      (do
                        let result_value : real :=
                          (add_real valueA_name (mult_real value1_name value2_name))
                        if ((eq_real result_value (0)) : Bool)
                        then
                          (do
                            let result_sign : (BitVec 1) :=
                              if ((BEq.beq rounding FPRounding_NEGINF) : Bool)
                              then 1#1
                              else 0#1
                            ((Sail.BitVec.castWidth ) <$> (FPZero result_sign
                              fmt.bits)))
                        else
                          (do
                            ((Sail.BitVec.castWidth ) <$> (FPRound__2 result_value fpcr rounding
                              fpexc fmt.bits))))))) ) : SailM (BitVec fmt.bits) )
      if (((! invalidop) && fpexc) : Bool)
      then
        (do
          (FPProcessDenorms3 typeA type1 type2 fmt.bits fpcr))
      else (pure (()))
      (pure (result)))
  else (pure (result))

def fpMulAdd (fmt : Format)
    (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) : Effects (BitVec
      fmt.bits) :=
  fpMulAddPrefix fmt (fpMulAddBody fmt addend op1 op2 fpcr fpexc)

private theorem fpMulAddSource (fmt : Format)
    (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    FPMulAdd__1 (real := real) addend op1 op2 fpcr fpexc =
      fpMulAddPrefixModel fmt op2 (fpMulAddBodyModel fmt addend op1 op2 fpcr fpexc) := rfl

private theorem fpMulAddPrefix_sail (fmt : Format) (op2 : BitVec fmt.bits)
    (next : Effects (BitVec fmt.bits)) :
    (fpMulAddPrefix fmt next).sail = fpMulAddPrefixModel fmt op2 next.sail := by
  cases fmt <;>
    simp (config := {decide := true}) only [fpMulAddPrefix, fpMulAddPrefixModel,
      Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sample, Effects.sail,
        Effects.sail_pure, estatem_pure_bind, estatem_bind_pure, scalar_sampleKind,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.true_eq, ↓reduceIte,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure] <;> rfl


private theorem fpAddBody_sail (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (fpAddBody (real := real) fmt op1 op2 fpcr fpexc).sail =
      fpAddBodyModel fmt op1 op2 fpcr fpexc := by
  unfold fpAddBody fpAddBodyModel
  conv =>
    rhs
    rw [rounding_model, pure_bind]
  refine alignRefinedBind (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc) (FPUnpack__1 op1 fpcr fpexc)
    (unpackWithExceptions_sail fmt op1 fpcr fpexc) ?_
  intro firstOperand
  refine alignRefinedBind (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc) (FPUnpack__1 op2 fpcr fpexc)
    (unpackWithExceptions_sail fmt op2 fpcr fpexc) ?_
  intro secondOperand
  refine alignRefinedBind (processNaNs fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr
    fpexc)
    (processNaNs_returns fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc)
      (FPProcessNaNs__1 firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc)
    (processNaNs_sail fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc) ?_
  intro selected
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true,
      dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect,
        Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, round_mode_sail,
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, round_mode_sail, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem fpAdd_sail (fmt : Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (fpAdd (real := real) fmt op1 op2 fpcr fpexc).sail =
      FPAdd__1 op1 op2 fpcr fpexc := by
  rw [fpAdd, fpAddPrefix_sail fmt op2, fpAddBody_sail, fpAddSource]


private theorem fpSubBody_sail (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (fpSubBody (real := real) fmt op1 op2 fpcr fpexc).sail =
      fpSubBodyModel fmt op1 op2 fpcr fpexc := by
  unfold fpSubBody fpSubBodyModel
  conv =>
    rhs
    rw [rounding_model, pure_bind]
  refine alignRefinedBind (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc) (FPUnpack__1 op1 fpcr fpexc)
    (unpackWithExceptions_sail fmt op1 fpcr fpexc) ?_
  intro firstOperand
  refine alignRefinedBind (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc) (FPUnpack__1 op2 fpcr fpexc)
    (unpackWithExceptions_sail fmt op2 fpcr fpexc) ?_
  intro secondOperand
  refine alignRefinedBind (processNaNs fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr
    fpexc)
    (processNaNs_returns fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc)
      (FPProcessNaNs__1 firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc)
    (processNaNs_sail fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr fpexc) ?_
  intro selected
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true,
      dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect,
        Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, round_mode_sail,
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, round_mode_sail, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem fpSub_sail (fmt : Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (fpSub (real := real) fmt op1 op2 fpcr fpexc).sail =
      FPSub__1 op1 op2 fpcr fpexc := by
  rw [fpSub, fpSubPrefix_sail fmt op2, fpSubBody_sail, fpSubSource]


private theorem fpMulBody_sail (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpMulBody (real := real) fmt op1 op2 fpcr).sail =
      fpMulBodyModel fmt op1 op2 fpcr := by
  unfold fpMulBody fpMulBodyModel
  refine alignRefinedBind (unpack fmt op1 fpcr)
    (unpack_returns fmt op1 fpcr) (FPUnpack op1 fpcr)
    (unpack_sail fmt op1 fpcr) ?_
  intro firstOperand
  refine alignRefinedBind (unpack fmt op2 fpcr)
    (unpack_returns fmt op2 fpcr) (FPUnpack op2 fpcr)
    (unpack_sail fmt op2 fpcr) ?_
  intro secondOperand
  refine alignRefinedBind (processNaNs fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true)
    (processNaNs_returns fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true)
      (FPProcessNaNs firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr)
    (processNaNs_sail fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true) ?_
  intro selected
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true,
      dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect,
        Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, round_default_mode_sail,
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, round_default_mode_sail, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem fpMul_sail (fmt : Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpMul (real := real) fmt op1 op2 fpcr).sail =
      FPMul op1 op2 fpcr := by
  rw [fpMul, fpMulPrefix_sail fmt op2, fpMulBody_sail, fpMulSource]


private theorem fpDivBody_sail (fmt : Format)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpDivBody (real := real) fmt op1 op2 fpcr).sail =
      fpDivBodyModel fmt op1 op2 fpcr := by
  unfold fpDivBody fpDivBodyModel
  refine alignRefinedBind (unpack fmt op1 fpcr)
    (unpack_returns fmt op1 fpcr) (FPUnpack op1 fpcr)
    (unpack_sail fmt op1 fpcr) ?_
  intro firstOperand
  refine alignRefinedBind (unpack fmt op2 fpcr)
    (unpack_returns fmt op2 fpcr) (FPUnpack op2 fpcr)
    (unpack_sail fmt op2 fpcr) ?_
  intro secondOperand
  refine alignRefinedBind (processNaNs fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true)
    (processNaNs_returns fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true)
      (FPProcessNaNs firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr)
    (processNaNs_sail fmt firstOperand.val.1 secondOperand.val.1 op1 op2 fpcr true) ?_
  intro selected
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true,
      dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect,
        Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, round_default_mode_sail,
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, round_default_mode_sail, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem fpDiv_sail (fmt : Format) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpDiv (real := real) fmt op1 op2 fpcr).sail =
      FPDiv op1 op2 fpcr := by
  rw [fpDiv, fpDivPrefix_sail fmt op2, fpDivBody_sail, fpDivSource]


private theorem fpMulAddBody_sail (fmt : Format)
    (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (fpMulAddBody (real := real) fmt addend op1 op2 fpcr fpexc).sail =
      fpMulAddBodyModel fmt addend op1 op2 fpcr fpexc := by
  unfold fpMulAddBody fpMulAddBodyModel
  refine alignRefinedBind (unpackWithExceptions fmt addend fpcr fpexc)
    (unpackWithExceptions_returns fmt addend fpcr fpexc) (FPUnpack__1 addend fpcr fpexc)
    (unpackWithExceptions_sail fmt addend fpcr fpexc) ?_
  intro addendValue
  refine alignRefinedBind (unpackWithExceptions fmt op1 fpcr fpexc)
    (unpackWithExceptions_returns fmt op1 fpcr fpexc) (FPUnpack__1 op1 fpcr fpexc)
    (unpackWithExceptions_sail fmt op1 fpcr fpexc) ?_
  intro firstOperand
  refine alignRefinedBind (unpackWithExceptions fmt op2 fpcr fpexc)
    (unpackWithExceptions_returns fmt op2 fpcr fpexc) (FPUnpack__1 op2 fpcr fpexc)
    (unpackWithExceptions_sail fmt op2 fpcr fpexc) ?_
  intro secondOperand
  conv =>
    rhs
    rw [rounding_model, pure_bind]
  refine alignRefinedBind (processNaNs3 fmt addendValue.val.1 firstOperand.val.1
    secondOperand.val.1 addend op1 op2 fpcr fpexc)
    (processNaNs3_returns fmt addendValue.val.1 firstOperand.val.1 secondOperand.val.1 addend op1
      op2 fpcr fpexc) (FPProcessNaNs3__1 addendValue.val.1 firstOperand.val.1 secondOperand.val.1
      addend op1 op2 fpcr fpexc)
    (processNaNs3_sail fmt addendValue.val.1 firstOperand.val.1 secondOperand.val.1 addend op1 op2
      fpcr fpexc) ?_
  intro selected
  rcases selected with ⟨⟨done, bits⟩, notNaNs⟩
  cases done <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, dite_true,
      dite_false,
      ite_true, ite_false, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect,
        Effects.sail_if, sail_dif, pure_sail,
      Effects.sail_signal, Effects.sail_alternateFP, processDenorms_sail, processDenorms3_sail,
      defaultNaN_sail, infinity_model, zero_model, round_mode_sail,
      Sail.BitVec.castWidth_eq, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
  all_goals
    try
      simp only [Effects.alternateModel, bind_assoc]
      congr 1
      funext supported
      cases supported <;>
        simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind, bind_assoc,
          Bool.false_and]
  all_goals
    repeat' (first
      | rfl
      | (split <;> rename_i branch <;> try simp only [branch, dite_eq_left, dite_eq_right,
          ↓reduceIte, Effects.sail_bind_effect, Effects.sail_map_effect, Effects.sail_if,
          pure_sail, round_mode_sail, Sail.BitVec.castWidth_eq,
          bind_assoc, pure_bind]))

theorem fpMulAdd_sail (fmt : Format) (addend op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc :
  Bool) :
    (fpMulAdd (real := real) fmt addend op1 op2 fpcr fpexc).sail =
      FPMulAdd__1 addend op1 op2 fpcr fpexc := by
  rw [fpMulAdd, fpMulAddPrefix_sail fmt op2, fpMulAddBody_sail, fpMulAddSource]



theorem fpAdd_default_sail (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpAdd (real := real) fmt a b fpcr true).sail = FPAdd a b fpcr := by
  simpa only [FPAdd] using fpAdd_sail (real := real) fmt a b fpcr true

theorem fpSub_default_sail (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpSub (real := real) fmt a b fpcr true).sail = FPSub a b fpcr := by
  simpa only [FPSub] using fpSub_sail (real := real) fmt a b fpcr true

theorem fpMulAdd_default_sail (fmt : Format) (a b c : BitVec fmt.bits) (fpcr : BitVec 64) :
    (fpMulAdd (real := real) fmt a b c fpcr true).sail = FPMulAdd a b c fpcr := by
  simpa only [FPMulAdd] using fpMulAdd_sail (real := real) fmt a b c fpcr true
end IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
