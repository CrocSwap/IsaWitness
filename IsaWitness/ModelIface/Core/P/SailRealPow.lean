module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow
public section
/-! Core.P (ct-1 C9): `npow_eq_spec` from the model theorem. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Core.P.SailRealPow

theorem npow_eq_spec {R : Type} [Sail.SailReal R] (x : R) (n : Nat) :
    Sail.SailReal.npow x n = Sail.realNpowSpec Sail.SailReal.mul Sail.SailReal.one x n :=
  Sail.SailReal.npow_eq_spec x n

end IsaWitness.ModelIface.Core.P.SailRealPow
