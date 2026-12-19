/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserCycleSplitP

@[expose] public noncomputable section

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- `FormAvoidsOkP` with the per-step writes half over lawful carriers. -/
def FormAvoidsOkPL (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ cs ∈ d.witness.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (x : d.witness.spec.Fields),
      ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) (cs.prog real x)) ∧
    ∀ k ∈ d.witness.effects.calls,
      ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false

end IsaWitness.Std.Cycle
