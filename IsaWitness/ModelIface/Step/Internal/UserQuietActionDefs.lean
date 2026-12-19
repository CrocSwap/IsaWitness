/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open Sail
open ArmFull
namespace IsaWitness.ModelIface.Step.Export.UserQuiet
set_option autoImplicit false

variable {α : Type}

/-- Reads, checks and errors can be sequenced without changing events. -/
def ReadOnly (m : SailM α) : Prop :=
  ∀ s, match m s with
  | .ok _ t | .error _ t => t.events = s.events

end IsaWitness.ModelIface.Step.Export.UserQuiet
