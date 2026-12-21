/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
/-- The assertion excludes SError but permits an unrelated architectural or model error. -/
def AvoidsSErrorAt {α : Type} (action : SailM α) (s : State) : Prop :=
  ∀ (iesb : Bool) (t : State), action s ≠ .error (.User (.Error_SError iesb)) t

end IsaWitness.Std.UserView
