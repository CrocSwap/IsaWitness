/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.DotProduct
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate
set_option autoImplicit false

private theorem shift_even (a : Int) : Int.shiftl (Int.shiftr a 1) 1 = (a / 2) * 2 := by
  rfl

private theorem sqrtArgument_min (a : Int) (low : 128 ≤ a) : 257 ≤ sqrtArgument a := by
  unfold sqrtArgument
  split
  · omega
  · rw [shift_even]; omega

private theorem sqrtContinue_stop (a b : Int) (ha : 257 ≤ a) (hb : 1022 ≤ b) :
    sqrtContinue a b = false := by
  have mul : 257 * 1023 ≤ a * (b + 1) := Int.mul_le_mul ha (by omega) (by decide) (by omega)
  have final : 257 * 1023 * 1023 ≤ a * (b + 1) * (b + 1) :=
    Int.mul_le_mul mul (by omega) (by decide) (by
      exact Int.mul_nonneg (by omega) (by omega))
  simp only [sqrtContinue, decide_eq_false_iff_not]
  omega

private theorem sqrtWalk_spec (a : Int) (ha : 257 ≤ a) (spare : Nat) (hs : 0 < spare) :
    ∀ (fuel : Nat) (b : Int), 512 ≤ b → b ≤ 1022 → 1022 ≤ b + fuel →
      512 ≤ sqrtWalk a fuel b ∧ sqrtWalk a fuel b ≤ 1022 ∧
        sailWhileFuelM (m := SailM) (spare + fuel) (fun x => pure (sqrtContinue a x)) b
          (fun x => pure (x + 1)) = pure (sqrtWalk a fuel b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b low high reaches
    have stop := sqrtContinue_stop a b ha (by omega)
    cases spare with
    | zero => omega
    | succ k =>
      simp only [sqrtWalk, sailWhileFuelM, pure_bind, stop,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨low, high, trivial⟩
  | succ fuel ih =>
    intro b low high reaches
    rw [Nat.add_succ spare fuel]
    cases step : sqrtContinue a b
    · simp only [sqrtWalk, sailWhileFuelM, pure_bind, step, Bool.false_eq_true, ↓reduceIte]
      exact ⟨low, high, trivial⟩
    · have below : b < 1022 := by
        by_cases before : b < 1022
        · exact before
        · rw [sqrtContinue_stop a b ha (by omega)] at step
          contradiction
      have h := ih (b + 1) (by omega) (by omega) (by omega)
      simpa only [sqrtWalk, sailWhileFuelM, pure_bind, step, ↓reduceIte] using h

private theorem sqrtEstimate_bounds (a : Int) (ha : 128 ≤ a) :
    256 ≤ sqrtEstimate a ∧ sqrtEstimate a < 512 := by
  have h := sqrtWalk_spec (sqrtArgument a) (sqrtArgument_min a ha) 1048066 (by decide)
    510 512 (by decide) (by decide) (by decide)
  unfold sqrtEstimate
  omega

private theorem recipEstimate_bounds (a : Int) (ha : 256 ≤ a) (hb : a < 512) :
    256 ≤ recipEstimate a ∧ recipEstimate a < 512 := by
  unfold recipEstimate
  have denom : 0 < a * 2 + 1 := by omega
  have low : 511 ≤ 524288 / (a * 2 + 1) := by
    apply (Int.le_ediv_iff_mul_le denom).2
    omega
  have high : 524288 / (a * 2 + 1) < 1023 := by
    apply (Int.ediv_lt_iff_lt_mul denom).2
    omega
  omega

private theorem fdiv_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fdiv_int a b = a / b := by
  have an : ¬ a < 0 := by omega
  have bn : ¬ b < 0 := by omega
  simp [fdiv_int, an, bn, Int.tdiv_eq_ediv_of_nonneg ha]

private theorem recipEstimate_run {real : Type} [SailReal real] (a : Int) (ha : 256 ≤ a) (hb : a < 512) (s : State) :
    RecipEstimate (real := real) a false s = .ok (recipEstimate a) (bumpState 811 s) := by
  have bounds := recipEstimate_bounds a ha hb
  simp only [RecipEstimate, Bool.not_false, ↓reduceIte, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
    occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, decide_eq_true ha, decide_eq_true hb, Bool.true_and]
  have e : fdiv_int (fdiv_int (2 ^ (19 : Int)) (a * 2 + 1) + 1) 2 = recipEstimate a := by
    change fdiv_int (fdiv_int 524288 (a * 2 + 1) + 1) 2 = recipEstimate a
    rw [fdiv_nonneg 524288 _ (by decide) (by omega), fdiv_nonneg _ 2 (by
      have nonnegative := Int.ediv_nonneg (a := 524288) (b := a * 2 + 1) (by decide) (by omega)
      omega) (by decide)]
    rfl
  rw [e]
  simp [bounds.1, bounds.2, EStateM.pure]

private theorem sqrtEstimate_run {real : Type} [SailReal real] (a : Int)
    (ha : 128 ≤ a) (hb : a < 512) (s : State) :
    RecipSqrtEstimate (real := real) a false s =
      .ok (sqrtEstimate a) (bumpState 816 (bumpState 815 s)) := by
  let norm := sqrtArgument a
  let b := sqrtWalk norm 510 512
  have walk := sqrtWalk_spec norm (sqrtArgument_min a ha) 1048066 (by decide)
    510 512 (by decide) (by decide) (by decide)
  have walked : sailWhileFuelM (m := SailM) 1048576
      (fun x : Int => EStateM.pure (norm * (x + 1) * (x + 1) <b (2 ^ (28 : Int))))
      512 (fun x => EStateM.pure (x + 1)) = EStateM.pure b := walk.2.2
  have final : fdiv_int (b + 1) 2 = sqrtEstimate a :=
    fdiv_nonneg _ _ (by have := walk.1; change 512 ≤ b at this; omega) (by decide)
  have range := sqrtEstimate_bounds a ha
  have branch : (if (a <b 256) then a * 2 + 1 else (Int.shiftl (Int.shiftr a 1) 1 + 1) * 2) = norm := by
    simp [norm, sqrtArgument]
  simp only [RecipSqrtEstimate, Bool.not_false, ↓reduceIte, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
    occLabel_run, PreSail.undefined_bool_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, decide_eq_true ha, decide_eq_true hb, Bool.true_and]
  rw [branch, walked]
  simp [final, range.1, range.2, EStateM.pure]

private theorem estimateArg_eq (x : BitVec 32) : estimateArg x = (x.toNat / 8388608 : Nat) := by
  change (((x.toNat >>> 23) % 512 : Nat) : Int) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  omega

private theorem estimateArg_lt (x : BitVec 32) : estimateArg x < 512 := by
  rw [estimateArg_eq]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  omega

private theorem recipGuard (x : BitVec 32) :
    ((BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access x 31])) == 0#1) =
      decide (estimateArg x < 256) := by
  have bit : Sail.BitVec.access x 31 = BitVec.ofBool (x.getLsbD 31) := rfl
  rw [bit, BitVec.getLsbD_succ_last, estimateArg_eq]
  by_cases h : 2147483648 ≤ x.toNat
  · have range : ¬ ((x.toNat / 8388608 : Nat) : Int) < 256 := by omega
    rw [decide_eq_true (show (2 : Nat) ^ 31 ≤ x.toNat from h), decide_eq_false range]
    rfl
  · have range : ((x.toNat / 8388608 : Nat) : Int) < 256 := by omega
    rw [decide_eq_false (show ¬ (2 : Nat) ^ 31 ≤ x.toNat from h), decide_eq_true range]
    rfl

private theorem sqrtGuard (x : BitVec 32) :
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x 31 30)) == 0#2) =
      decide (estimateArg x < 128) := by
  rw [estimateArg_eq]
  have zeroCheck : (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x 31 30) == 0#2) =
      decide ((x.toNat >>> 30) % 4 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  rw [zeroCheck, Nat.shiftRight_eq_div_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  change x.toNat / 1073741824 % 4 = 0 ↔ ((x.toNat / 8388608 : Nat) : Int) < 128
  omega

theorem laneModel_run {real : Type} [SailReal real] (sqrt : Bool) (x : BitVec 32) (s : State) :
    laneModel (real := real) sqrt x s =
      .ok (laneValue sqrt x) (BtiStep.bumpsState (laneSites sqrt x) s) := by
  have high := estimateArg_lt x
  have widthValid : ((32 : Nat) == 32) = true := rfl
  have rawRecip :
      ((BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access x
        (Sail.Int.toNatChecked (↑(32 : Nat) - 1))])) == 0#1) = decide (estimateArg x < 256) :=
    recipGuard x
  have rawSqrt :
      ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (↑(32 : Nat) - 1)) (Sail.Int.toNatChecked (↑(32 : Nat) - 2)))) == 0#2) =
        decide (estimateArg x < 128) := sqrtGuard x
  have arg : ((Sail.BitVec.extractLsb x 31 23).toNat : Int) = estimateArg x := rfl
  cases sqrt
  · by_cases low : estimateArg x < 256
    · simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRecipEstimate, Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawRecip, laneValue, laneSites, shortInput, decide_eq_true low, List.append_nil,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq] <;> rfl
    · have run (t : State) := recipEstimate_run (real := real) (estimateArg x) (by omega) high t
      simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRecipEstimate, Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawRecip, laneValue, laneSites, shortInput, decide_eq_false low,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq, arg, run] <;> rfl
  · by_cases low : estimateArg x < 128
    · simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRSqrtEstimate, Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawSqrt, laneValue, laneSites, shortInput, decide_eq_true low, List.append_nil,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq] <;> rfl
    · have run (t : State) := sqrtEstimate_run (real := real) (estimateArg x) (by omega) high t
      simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRSqrtEstimate, Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawSqrt, laneValue, laneSites, shortInput, decide_eq_false low,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq, arg, run] <;> rfl

end IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate
