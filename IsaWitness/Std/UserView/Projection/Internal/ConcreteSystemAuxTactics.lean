/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemUnallocatedAgreement
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemAuxScope

namespace IsaWitness.Std.UserView.ConcreteSystemAux
open Sail ArmFull IsaWitness.Std.UserView
open ConcreteSystemAgreement
set_option autoImplicit false
public section

abbrev InScope {α : Type} (p : SailM α) := Agreement ConcreteSystemAuxScope.direct p

macro "systemAuxStep" : tactic =>
  `(tactic| repeat' first
  | ev_system_known IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf using ConcreteSystemAuxScope.direct
  | scoped_system_step ConcreteSystemAuxScope.direct
      leaf IsaWitness.Std.UserView.ConcreteSystemAux.Leaf member system_aux_member)

end
end IsaWitness.Std.UserView.ConcreteSystemAux
