/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ScopedWalkQuietV3

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

def ScopedWalkQuietV3E {ε α : Type} (scope : State → Prop) (m : SailME ε α) : Prop :=
  ScopedWalkQuietV3 scope (ExceptT.run m) ∧
  (∀ {s t : State} {r : Except (Sail.Error exception ⊕ ε) α}, scope s → ExceptT.run m s = .ok r t → scope t)

end IsaWitness.Std.Leak
end
