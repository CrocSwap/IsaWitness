/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.STwoRunE
public import IsaWitness.Release.TwoRun.CycleDecAluShift
public import IsaWitness.Release.TwoRun.MemReadPProof
public import IsaWitness.Release.Export.FormsStepLoadStorePair

/-! Pairing across normal returns and unreachable error outcomes. -/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

/-- An error-parameterized pair is a plain pair (any error label) when the first run cannot
fail. -/
theorem SPairAtE.toSPairAt_noerr {ε α β : Type} {er : Event → Event} {E : State → State → Prop}
    {Se S' : SLab} {V : α → β → Prop} {m : EStateM ε State α} {m' : EStateM ε State β}
    {s s' : State} (h : SPairAtE er E S' V m m' s s') (hno : ∀ e t, m s = .error e t → False) :
    SPairAt er Se S' V m m' s s' := by
  unfold SPairAtE SPairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => exact (hno e t h₁).elim

/-- A conjunct kept by both runs on their normal outcomes joins the output state invariant. -/
theorem SPairAt.strengthen_ok {ε α β : Type} {er : Event → Event} {Se : SLab} {L' : Lab}
    {I' X : State → Prop} {V : α → β → Prop} {m : EStateM ε State α}
    {m' : EStateM ε State β} {s s' : State} (h : SPairAt er Se ⟨L', I'⟩ V m m' s s')
    (hX : ∀ a t, m s = .ok a t → X t) (hX' : ∀ b t, m' s' = .ok b t → X t) :
    SPairAt er Se ⟨L', fun u => I' u ∧ X u⟩ V m m' s s' := by
  unfold SPairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at h
      exact ⟨h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, hX a t h₁⟩, ⟨h.2.2.2.2, hX' b t' h₂⟩⟩
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h.elim
    | error e' t' => rw [h₁, h₂] at h; exact h

end IsaWitness.Release.TwoRun
