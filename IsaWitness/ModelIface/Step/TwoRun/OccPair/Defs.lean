/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.CycleReadsDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView.CycleReads
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Two successful runs from `V`-agreeing states with equal choice inputs end `V`-agreeing, with
equal choice inputs and `Rv`-related values. -/
def CPair {α β : Type} (V : List Loc) (Rv : α → β → Prop) (p : SailM α) (q : SailM β) : Prop :=
  ∀ s₁ s₂, Agree V s₁.regs s₂.regs → s₁.choiceState = s₂.choiceState →
    s₁.choiceOcc = s₂.choiceOcc → ∀ v₁ t₁ v₂ t₂, p s₁ = .ok v₁ t₁ → q s₂ = .ok v₂ t₂ →
    Rv v₁ v₂ ∧ Agree V t₁.regs t₂.regs ∧ t₁.choiceState = t₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc

/-- `PSTATE` values agreeing on `EL` and `nRW` (the only `PSTATE` fields a draw may depend on). -/
def PsEq (a b : ProcState) : Prop := a.EL = b.EL ∧ a.nRW = b.nRW

/-- A per-run keep: every successful run leaves registers, `choiceState` and `choiceOcc` as they
were. -/
def Keep {α : Type} (p : SailM α) : Prop :=
  ∀ s v t, p s = .ok v t → queryInputs t = queryInputs s

end IsaWitness.ModelIface.Step.TwoRun
