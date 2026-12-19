/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyArithmetic

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

/-- Some execution branch contains an explicit raise of the given exception. -/
def RaisesIn {α : Type} (e : exception) (m : Effects α) : Prop :=
  match m with
  | .pure _ => False
  | .alternate k | .query _ k => ∃ b, RaisesIn e (k b)
  | .ufc k | .tinyRound _ k | .bump _ k | .fpException _ _ k => RaisesIn e k
  | .choose _ _ _ _ k => ∃ v, RaisesIn e (k v)
  | .raise err => err = e

theorem FpOnly.noRaise {α : Type} {m : Effects α} (h : FpOnly m) (e : exception) :
    ¬ RaisesIn e m := by
  induction m <;> simp only [RaisesIn, FpOnly, not_exists] at * <;> first
    | contradiction
    | exact not_false
    | apply_assumption; exact h
    | intro v; apply_assumption; exact h v

theorem fpEffectsNoRaise {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (a b c : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) (e : exception) :
    ¬ RaisesIn e (fpAdd (real := real) fmt a b fpcr exc) ∧
    ¬ RaisesIn e (fpSub (real := real) fmt a b fpcr exc) ∧
    ¬ RaisesIn e (fpMul (real := real) fmt a b fpcr) ∧
    ¬ RaisesIn e (fpDiv (real := real) fmt a b fpcr) ∧
    ¬ RaisesIn e (fpMulAdd (real := real) fmt a b c fpcr exc) :=
  ⟨(FpOnly.fpAdd (real := real) fmt a b fpcr exc).noRaise e,
    (FpOnly.fpSub (real := real) fmt a b fpcr exc).noRaise e,
    (FpOnly.fpMul (real := real) fmt a b fpcr).noRaise e,
    (FpOnly.fpDiv (real := real) fmt a b fpcr).noRaise e,
    (FpOnly.fpMulAdd (real := real) fmt a b c fpcr exc).noRaise e⟩

end IsaWitness.Release.Export.UserAccess
