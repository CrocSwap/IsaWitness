/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpRound

/-!
# Finite operand bounds and unpack invariants (`FormsStep`, D963)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
/-! ### FiniteOperands -/
variable {R : Type} [SailReal R] [Laws R]

-- CORE: bound the integer fraction and binary exponent separately before combining them.
def fractionRatio {width : Nat} (fraction : BitVec width) (fits : width ≤ 52) :
    BoundedRatio 106 (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))) :=
  let significand :=
    BoundedRatio.integer (fraction.toNat : Int) 53
      (Nat.lt_of_lt_of_le fraction.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  let scale := BoundedRatio.binaryPower (R := R) (-(width : Int)) 53 (by
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)
  significand.multiply scale

def finiteNormal {width : Nat} (fraction : BitVec width) (fits : width ≤ 52)
    (exponent : Int) (expFits : exponent.natAbs < 1100) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) exponent)
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width :
          Int)))))) :=
  let implicitOne := BoundedRatio.integer (R := R) 1 1 (by decide)
  let sig := implicitOne.sum (fractionRatio (R := R) fraction fits)
  let scale := BoundedRatio.binaryPower (R := R) exponent 1100 expFits
  (scale.multiply sig).widen (by decide)

def finiteDenormal {width : Nat} (fraction : BitVec width) (fits : width ≤ 52)
    (exponent : Int) (expFits : exponent.natAbs < 1100) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) exponent)
        (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int))))) :=
  let sig := fractionRatio (R := R) fraction fits
  let scale := BoundedRatio.binaryPower (R := R) exponent 1100 expFits
  (scale.multiply sig).widen (by decide)

theorem exponent_fits {width : Nat} (exponent : BitVec width)
    (bias : Nat) (biasFits : bias ≤ 1023)
    (maxExponent : exponent.toNat ≤ bias + 1024) :
    (((exponent.toNat : Int) - (bias : Int)).natAbs) < 1100 := by
  have lower : -1100 < (exponent.toNat : Int) - (bias : Int) := by omega
  have upper : (exponent.toNat : Int) - (bias : Int) < 1100 := by omega
  omega

def finiteHalf (exponent : BitVec 5) (fraction : BitVec 10) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 15))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 15 (by decide) (by
    have := exponent.isLt
    omega))

def finiteSingle (exponent : BitVec 8) (fraction : BitVec 23) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 127))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-23))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 127 (by decide) (by
    have := exponent.isLt
    omega))

def finiteDouble (exponent : BitVec 11) (fraction : BitVec 52) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 1023))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-52))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 1023 (by decide) (by
    have := exponent.isLt
    omega))

-- CORE: the decoded fraction is nonzero on the denormal path, and each scale is positive.
private theorem twoPower_positive (exponent : Int) : lt SailReal.zero (real_power (2 : R) exponent)
  = true := by
  have pos : lt (SailReal.zero : R) (ofInt 2) = true := ofInt_lt_of_lt (by decide)
  have natPos (n : Nat) : lt (SailReal.zero : R) (npow (ofInt 2) n) = true := by
    rw [npow_eq_spec]
    induction n with
    | zero => exact one_pos
    | succ n ih => exact mul_pos ih pos
  cases exponent with
  | ofNat n => exact natPos n
  | negSucc n => exact inv_pos (natPos (n + 1))

theorem finiteDenormal_nonzero {width : Nat} (fraction : BitVec width) (exponent : Int)
    (nonzero : IsZero fraction ≠ true) :
    (mult_real (real_power (2 : R) exponent)
      (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int))))) ≠
      (SailReal.zero : R) := by
  have nonzeroNat : fraction.toNat ≠ 0 := by
    intro same
    have eq : fraction = 0 := BitVec.eq_of_toNat_eq (by simpa using same)
    subst fraction
    apply nonzero
    simp [IsZero, Sail.BitVec.length]
  have fractionPos : lt (SailReal.zero : R) (to_real fraction.toNat) = true :=
    ofInt_lt_of_lt (by omega)
  exact pos_ne_zero (mul_pos (twoPower_positive exponent)
    (mul_pos fractionPos (twoPower_positive (-(width : Int)))))

theorem finiteNormal_nonzero {width : Nat} (fraction : BitVec width) (exponent : Int) :
    (mult_real (real_power (2 : R) exponent)
      (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width :
        Int)))))) ≠
      (SailReal.zero : R) := by
  let term : R := mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))
  have nonnegative : le SailReal.zero term = true :=
    Laws.mul_nonneg _ _ (ofNat_nonneg _) (le_of_lt (twoPower_positive _))
  have atLeastOne := Laws.add_le_add_left SailReal.zero term one nonnegative
  rw [Laws.add_zero] at atLeastOne
  have significand : lt SailReal.zero (add one term) = true := by
    apply not_le_iff_lt.mp
    cases reverse : le (add one term) SailReal.zero
    · rfl
    · have contrary := Laws.le_trans _ _ _ atLeastOne reverse
      rw [one_not_le_zero] at contrary
      cases contrary
  exact pos_ne_zero (mul_pos (twoPower_positive exponent) significand)

/-! ### UnpackBounds/Defs -/
def ensures {α : Type} (m : Effects α) (property : α → Prop) : Prop :=
  ∀ (s t : State) (v : α), m.sail s = .ok v t → property v

namespace Effects

end Effects

def finiteType (kind : FPType) : Prop :=
  kind = .FPType_Zero ∨ kind = .FPType_Denormal ∨ kind = .FPType_Nonzero

variable {R : Type} [SailReal R] [SailReal.Laws R]

def withinFinite (value : FPType × R) : Prop :=
  finiteType value.1 → Nonempty (BoundedRatio 1280 value.2)

def checkedOperand (value : FPType × R) : Prop :=
  withinFinite value ∧
    (finiteType value.1 → value.1 ≠ FPType_Zero → value.2 ≠ (Sail.SailReal.zero : R))

/-! ### UnpackBounds -/
namespace Effects

theorem ensures_pure {α : Type} {v : α} {property : α → Prop} (h : property v) :
    Effects.Returns (pure v) property := h

theorem ensures_seq {α β : Type} {m : Effects α} {k : α → Effects β} {property : β → Prop}
    (h : ∀ x, (k x).Returns property) : (m >>= k).Returns property :=
  Effects.returns_bind (Effects.returns_all m) (fun x _ => h x)

theorem ensures_if {α : Type} (condition : Prop) [Decidable condition]
    {yes no : Effects α} {property : α → Prop}
    (hy : condition → yes.Returns property) (hn : ¬condition → no.Returns property) :
    (if condition then yes else no).Returns property := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using hy h
  · simpa only [ite_eq_right h] using hn h

theorem Returns.sound {α : Type} {m : Effects α} {property : α → Prop}
    (h : m.Returns property) : ensures m property := by
  intro s t v ran
  have eq := congrArg (fun (p : Effects α) => p.sail s)
    (Effects.refineResult_bind m h (fun a => pure a))
  change (Effects.sail (Effects.refineResult m h >>= fun a => pure a.val)) s =
    (Effects.sail (m >>= fun a => pure a)) s at eq
  rw [Effects.sail_bind_effect, Effects.sail_bind_effect] at eq
  change EStateM.bind (Effects.refineResult m h).sail (fun a => (pure a.val : Effects α).sail) s =
    EStateM.bind m.sail (fun a => (pure a : Effects α).sail) s at eq
  simp only [EStateM.bind, ran, Effects.sail, EStateM.pure] at eq
  cases hget : (Effects.refineResult m h).sail s with
  | error e state => rw [hget] at eq; cases eq
  | ok a state =>
    rw [hget] at eq
    have same := (EStateM.Result.ok.inj eq).1
    exact same ▸ a.property

end Effects

variable {R : Type} [SailReal R] [SailReal.Laws R]

private theorem finiteZero : checkedOperand (FPType_Zero, (0 : R)) :=
  ⟨fun _ => ⟨BoundedRatio.integer 0 1280 (by exact Nat.pow_pos (by decide))⟩,
    fun _ impossible => False.elim (impossible rfl)⟩

omit [SailReal.Laws R] in
private theorem finiteOther {x : R} {kind : FPType} (h : ¬ finiteType kind) :
    checkedOperand (kind, x) :=
  ⟨fun hk => False.elim (h hk), fun hk _ => False.elim (h hk)⟩

private theorem finiteSign (sign : BitVec 1) {operand : FPType × R} (h : checkedOperand operand) :
    checkedOperand (operand.1, if sign == 1#1 then neg_real operand.2 else operand.2) := by
  constructor
  · intro finite
    obtain ⟨bound⟩ := h.1 finite
    split
    · exact ⟨bound.negate⟩
    · exact ⟨bound⟩
  · intro finite kind
    split
    · exact FpRealLaws.neg_ne_zero (h.2 finite kind)
    · exact h.2 finite kind

private theorem bounds16 (fpval : BitVec 16) (fpcr : BitVec 64) :
    let exponent : BitVec 5 := Sail.BitVec.extractLsb fpval 14 10
    let fraction : BitVec 10 := Sail.BitVec.extractLsb fpval 9 0
    checkedOperand (if IsZero exponent then
      if IsZero fraction || ((_get_FPCRType_FZ16 fpcr) == 1#1) then (FPType_Zero, (0 : R))
      else (FPType_Denormal,
        mult_real (real_power (2 : R) (-14))
          (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10))))
    else if IsOnes exponent && ((_get_FPCRType_AHP fpcr) == 0#1) then
      if IsZero fraction then (FPType_Infinity, real_power (2 : R) 1000000)
      else
        (if (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access fraction 9])) == 1#1
         then FPType_QNaN else FPType_SNaN, 0)
    else (FPType_Nonzero,
      mult_real (real_power (2 : R) ((exponent.toNat : Int) - 15))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10)))))) := by
  dsimp only
  repeat' split
  · exact finiteZero
  · rename_i flush
    refine ⟨fun _ => ⟨finiteDenormal _ (by decide) (-14) (by decide)⟩, fun _ _ => ?_⟩
    apply finiteDenormal_nonzero
    intro zero
    apply flush
    simp only [zero, Bool.true_or]
  · exact finiteOther (by simp [finiteType])
  · exact finiteOther (by simp [finiteType])
  · exact finiteOther (by simp [finiteType])
  · exact ⟨fun _ => ⟨finiteHalf _ _⟩, fun _ _ => finiteNormal_nonzero _ _⟩

private theorem pairEta {a b : Type} (p : a × b) : (p.1, p.2) = p := by
  cases p
  rfl

private theorem boundsWide (expZero expOnes fracZero flush fz fpexc quiet : Bool)
    (fpcr : BitVec 64) (normal denormal infinityValue : R)
    (normalBound : BoundedRatio 1280 normal) (denormalBound : BoundedRatio 1280 denormal)
    (normalNonzero : normal ≠ (Sail.SailReal.zero : R))
    (denormalNonzero : fracZero ≠ true → denormal ≠ (Sail.SailReal.zero : R)) :
    (if expZero then
       if fracZero then pure (FPType_Zero, (0 : R))
       else if flush then
         if fz then do
           (if fpexc then Effects.signal .FPExc_InputDenorm fpcr else pure ())
           pure (FPType_Zero, (0 : R))
         else pure (FPType_Zero, (0 : R))
       else pure (FPType_Denormal, denormal)
     else pure (if expOnes then
       if fracZero then (FPType_Infinity, infinityValue)
       else (if quiet then FPType_QNaN else FPType_SNaN, (0 : R))
     else (FPType_Nonzero, normal)) : Effects (FPType × R)).Returns checkedOperand := by
  refine Effects.ensures_if (expZero = true) (property := checkedOperand) ?_ ?_ <;> intro
  · refine Effects.ensures_if (fracZero = true) (property := checkedOperand) ?_ ?_
    · intro
      exact Effects.ensures_pure finiteZero
    · intro fracNotZero
      refine Effects.ensures_if (flush = true) (property := checkedOperand) ?_ ?_ <;> intro
      · refine Effects.ensures_if (fz = true) (property := checkedOperand) ?_ ?_ <;> intro
        · cases fpexc
          · exact Effects.ensures_pure finiteZero
          · exact Effects.ensures_seq (fun _ => Effects.ensures_pure finiteZero)
        · exact Effects.ensures_pure finiteZero
      · exact Effects.ensures_pure ⟨fun _ => ⟨denormalBound⟩, fun _ _ => denormalNonzero
        fracNotZero⟩
  · apply Effects.ensures_pure
    repeat' split
    · exact finiteOther (by simp [finiteType])
    · exact finiteOther (by simp [finiteType])
    · exact finiteOther (by simp [finiteType])
    · exact ⟨fun _ => ⟨normalBound⟩, fun _ _ => normalNonzero⟩

-- CORE: the captured finite operand value remains a bounded rational through sign application.
theorem unpackBits_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    ((unpackBits (real := R) fmt fpval fpcr fpexc false)).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackBits
  iterate 4 (apply Effects.ensures_seq; intro)
  apply Effects.ensures_seq
  intro alt
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (p := fun p => checkedOperand (p.1, p.2.2)) ?_ ?_
  · cases fmt
    · simp (config := {decide := true}) only [Format.bits, Sail.BitVec.length, BitVec.reduceBEq,
        Bool.not_false, Bool.true_and, Bool.true_eq, ↓reduceIte]
      apply Effects.ensures_pure
      apply bounds16
    all_goals
      simp (config := {decide := true}) only [Format.bits, Sail.BitVec.length, BitVec.reduceBEq,
        Bool.not_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
        Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
    · iterate 2 (apply Effects.ensures_seq; intro)
      refine Effects.returns_bind (p := checkedOperand) ?_ ?_
      · let e : BitVec 8 := Sail.BitVec.extractLsb fpval 30 23
        let f : BitVec 23 := Sail.BitVec.extractLsb fpval 22 0
        let fz := (_get_FPCRType_FZ fpcr == 1#1) && !(alt && _get_FPCRType_AH fpcr == 1#1)
        let flush := fz || (alt && _get_FPCRType_FIZ fpcr == 1#1)
        let quiet := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access f 22])) == 1#1
        simp only [pairEta, Bool.false_eq_true, ↓reduceIte]
        exact boundsWide (IsZero e) (IsOnes e) (IsZero f) flush fz fpexc quiet fpcr _ _
          (real_power (2 : R) 1000000) (finiteSingle e f) (finiteDenormal f
            (by decide) (-126) (by decide))
          (finiteNormal_nonzero f _) (finiteDenormal_nonzero f (-126))
      · rintro ⟨kind, value⟩ h
        exact Effects.ensures_pure h
    · refine Effects.returns_bind (p := checkedOperand) ?_ ?_
      · let e : BitVec 11 := Sail.BitVec.extractLsb fpval 62 52
        let f : BitVec 52 := Sail.BitVec.extractLsb fpval 51 0
        let fz := (_get_FPCRType_FZ fpcr == 1#1) && !(alt && _get_FPCRType_AH fpcr == 1#1)
        let flush := fz || (alt && _get_FPCRType_FIZ fpcr == 1#1)
        let quiet := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access f 51])) == 1#1
        simp only [pairEta, Bool.false_eq_true, ↓reduceIte]
        exact boundsWide (IsZero e) (IsOnes e) (IsZero f) flush fz fpexc quiet fpcr _ _
          (real_power (2 : R) 1000000) (finiteDouble e f) (finiteDenormal f
            (by decide) (-1022) (by decide))
          (finiteNormal_nonzero f _) (finiteDenormal_nonzero f (-1022))
      · rintro ⟨kind, value⟩ h
        exact Effects.ensures_pure h
  · rintro ⟨kind, sign, value⟩ h
    exact Effects.ensures_pure (finiteSign sign h)

theorem unpackBase_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackBase (real := R) fmt fpval fpcr fpexc).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackBase
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBits_returns fmt fpval fpcr fpexc) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpackWithExceptions_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackWithExceptions (real := R) fmt fpval fpcr fpexc).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackWithExceptions
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBase_returns fmt fpval _ fpexc) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpack_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) :
    (unpack (real := R) fmt fpval fpcr).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpack
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBase_returns fmt fpval _ true) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpackBits_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    ensures (unpackBits (real := R) fmt fpval fpcr fpexc false)
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => (Effects.Returns.sound (unpackBits_returns fmt fpval fpcr fpexc) s t v ran).1

theorem unpackBase_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    ensures (unpackBase (real := R) fmt fpval fpcr fpexc)
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => (Effects.Returns.sound (unpackBase_returns fmt fpval fpcr fpexc) s t v ran).1

theorem unpack_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) :
    ensures (unpack (real := R) fmt fpval fpcr)
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => (Effects.Returns.sound (unpack_returns fmt fpval fpcr) s t v ran).1

theorem unpackWithExceptions_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    ensures (unpackWithExceptions (real := R) fmt fpval fpcr fpexc)
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran =>
    (Effects.Returns.sound (unpackWithExceptions_returns fmt fpval fpcr fpexc) s t v ran).1

end IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
