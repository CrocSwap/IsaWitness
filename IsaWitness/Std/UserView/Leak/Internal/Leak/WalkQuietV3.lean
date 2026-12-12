/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WalkEventV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

def WalkQuietV3 {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t →
    EventsPrefix s t ∧ ∀ e ∈ eventDelta s t, WalkEventV3 e

end IsaWitness.Std.Leak
end
