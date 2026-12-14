/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpKit

/-! # `Release.FormsStep.ScalarFpBridgeRound`: `EffectsEq` for `FpRound.round` (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option linter.defProp false

namespace IsaWitness.Release.FormsStep.ScalarFpBridgeRound
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit

private theorem earlyEq_rounding_cases {r γ : Type} (rnd : ArmFull.FPRounding)
    {f₁ : ArmFull.FPRounding → Forms.ScalarFP.Early r γ}
    {f₂ : ArmFull.FPRounding → FpBounds.Early r γ}
    (hf : ∀ x, EarlyEq (f₁ x) (f₂ x)) :
    EarlyEq (f₁ rnd) (f₂ rnd) := hf rnd

private theorem earlyEq_rounding_match {r γ : Type} (rnd : ArmFull.FPRounding)
    {a₁ b₁ c₁ d₁ e₁ f₁ : Forms.ScalarFP.Early r γ}
    {a₂ b₂ c₂ d₂ e₂ f₂ : FpBounds.Early r γ}
    (ha : EarlyEq a₁ a₂) (hb : EarlyEq b₁ b₂) (hc : EarlyEq c₁ c₂)
    (hd : EarlyEq d₁ d₂) (he : EarlyEq e₁ e₂) (hf : EarlyEq f₁ f₂) :
    EarlyEq (match rnd with
      | .FPRounding_TIEEVEN => a₁ | .FPRounding_POSINF => b₁ | .FPRounding_NEGINF => c₁
      | .FPRounding_ZERO => d₁ | .FPRounding_TIEAWAY => e₁ | .FPRounding_ODD => f₁)
      (match rnd with
      | .FPRounding_TIEEVEN => a₂ | .FPRounding_POSINF => b₂ | .FPRounding_NEGINF => c₂
      | .FPRounding_ZERO => d₂ | .FPRounding_TIEAWAY => e₂ | .FPRounding_ODD => f₂) := by
  cases rnd <;> assumption

private theorem earlyEq_prod_cases {r α β γ : Type} (p : α × β)
    {f₁ : α → β → Forms.ScalarFP.Early r γ} {f₂ : α → β → FpBounds.Early r γ}
    (hf : ∀ a b, EarlyEq (f₁ a b) (f₂ a b)) :
    EarlyEq (match p with | (a, b) => f₁ a b) (match p with | (a, b) => f₂ a b) := by
  cases p; exact hf _ _

private theorem iterateWhile_eq {α : Type} (c : α → Bool) (s : α → α) :
    ∀ (n : Nat) (x : α),
      Forms.ScalarFP.iterateWhile c s n x = FpBounds.iterateWhile c s n x := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    unfold Forms.ScalarFP.iterateWhile FpBounds.iterateWhile
    split
    · exact ih (s x)
    · rfl

public theorem toRoundInput {real : Type} [IsaWitness.ModelIface.Model.SailReal real] {op : real}
    (inp : Forms.ScalarFP.RoundInput op) : FpBounds.RoundInput op :=
  ⟨inp.nonzero, inp.rational.elim fun b => ⟨⟨b.numerator, b.denominator, b.positive,
    b.numerator_fits, b.denominator_fits, b.represents⟩⟩⟩

private theorem option_get_eq {α : Type} {o₁ o₂ : Option α} {h₁ : o₁.isSome} {h₂ : o₂.isSome}
    (h : o₁ = o₂) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

private theorem roundInput_left_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] {op : real}
    (inp : Forms.ScalarFP.RoundInput op) (e : Int) :
    inp.left e = (toRoundInput inp).left e := by
  unfold Forms.ScalarFP.RoundInput.left FpBounds.RoundInput.left
  exact option_get_eq (iterateWhile_eq _ _ _ _)

private theorem roundInput_right_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] {op : real}
    (inp : Forms.ScalarFP.RoundInput op) (e : Int) :
    inp.right e = (toRoundInput inp).right e := by
  unfold Forms.ScalarFP.RoundInput.right FpBounds.RoundInput.right
  apply option_get_eq
  rw [roundInput_left_eq inp e]
  exact iterateWhile_eq _ _ _ _

local macro "solve_early" : tactic => `(tactic|
  repeat (first
    | exact earlyEq_pure _
    | exact earlyEq_exit _
    | exact earlyEq_lift (effectsEq_pure _)
    | exact earlyEq_lift effectsEq_alternate
    | exact earlyEq_lift effectsEq_ask_aarch32
    | exact earlyEq_lift effectsEq_ask_streaming
    | exact earlyEq_lift effectsEq_ask_fullA64
    | exact earlyEq_lift effectsEq_markUnderflow
    | exact earlyEq_lift (effectsEq_markTinyRound _)
    | exact earlyEq_lift (effectsEq_sample _ _ _ _ _)
    | exact earlyEq_lift (effectsEq_signal _ _)
    | exact earlyEq_lift (effectsEq_raise _)
    | apply earlyEq_bind
    | apply earlyEq_seqRight
    | apply earlyEq_map
    | apply earlyEq_ite
    | apply earlyEq_dite
    | apply earlyEq_prod_cases
    | apply earlyEq_rounding_match
    | intro _))

private theorem round_eq_h {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (op : real) (inp : Forms.ScalarFP.RoundInput op)
    (fpcr : BitVec 64) (rnd : ArmFull.FPRounding) (fpexc : Bool) :
    EffectsEq (Forms.ScalarFP.round .half op inp fpcr rnd fpexc)
      (FpRound.round .half op (toRoundInput inp) fpcr rnd fpexc) := by
  unfold Forms.ScalarFP.round FpRound.round
  apply earlyEq_close
  unfold Forms.ScalarFP.roundEarly FpRound.roundEarly
  rw [roundInput_right_eq inp 0]
  solve_early

private theorem round_eq_s {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (op : real) (inp : Forms.ScalarFP.RoundInput op)
    (fpcr : BitVec 64) (rnd : ArmFull.FPRounding) (fpexc : Bool) :
    EffectsEq (Forms.ScalarFP.round .single op inp fpcr rnd fpexc)
      (FpRound.round .single op (toRoundInput inp) fpcr rnd fpexc) := by
  unfold Forms.ScalarFP.round FpRound.round
  apply earlyEq_close
  unfold Forms.ScalarFP.roundEarly FpRound.roundEarly
  rw [roundInput_right_eq inp 0]
  solve_early

private theorem round_eq_d {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (op : real) (inp : Forms.ScalarFP.RoundInput op)
    (fpcr : BitVec 64) (rnd : ArmFull.FPRounding) (fpexc : Bool) :
    EffectsEq (Forms.ScalarFP.round .double op inp fpcr rnd fpexc)
      (FpRound.round .double op (toRoundInput inp) fpcr rnd fpexc) := by
  unfold Forms.ScalarFP.round FpRound.round
  apply earlyEq_close
  unfold Forms.ScalarFP.roundEarly FpRound.roundEarly
  rw [roundInput_right_eq inp 0]
  solve_early

public theorem round_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (op : real) (inp₁ : Forms.ScalarFP.RoundInput op)
    (inp₂ : FpBounds.RoundInput op)
    (fpcr : BitVec 64) (rnd : ArmFull.FPRounding) (fpexc : Bool) :
    ∀ k, (Forms.ScalarFP.round fmt op inp₁ fpcr rnd fpexc).lower k =
      (FpRound.round (toFormat fmt) op inp₂ fpcr rnd fpexc).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  have heq : inp₂ = toRoundInput inp₁ := Subsingleton.elim _ _
  subst heq
  cases fmt
  · exact round_eq_h op inp₁ fpcr rnd fpexc
  · exact round_eq_s op inp₁ fpcr rnd fpexc
  · exact round_eq_d op inp₁ fpcr rnd fpexc

end IsaWitness.Release.FormsStep.ScalarFpBridgeRound
