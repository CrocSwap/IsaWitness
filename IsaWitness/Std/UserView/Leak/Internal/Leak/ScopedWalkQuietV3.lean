/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WalkEventV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

def ScopedWalkQuietV3 {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ s res u, scope s → m s = .ok res u →
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventV3 e

end IsaWitness.Std.Leak
end
