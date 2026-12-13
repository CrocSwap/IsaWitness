module
public import Sail
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow ([F], ct-1 C9)

Forms' real-power lemmas (v10 `Forms/ScalarFP/FiniteOperands`, `ConvertValue`) rewrite with the
model's `Sail.SailReal.npow_eq_spec` and unfold `Sail.realNpowSpec`. Under C9 they cite these
Core names instead: the two defining equations of `realNpowSpec` (rfl; C7 allows only rfl here).
`Sail.SailReal.npow_eq_spec` itself is not rfl, so Forms states its own copy by citing it as a term
(C9 restricts only unfold/simp/rw arguments), then rewrites with that copy.
-/
set_option autoImplicit false

namespace IsaWitness.ModelIface.ModelFacts.SailRealPow

theorem realNpowSpec_zero {R : Type} (mul : R → R → R) (one x : R) :
    Sail.realNpowSpec mul one x 0 = one := rfl

theorem realNpowSpec_succ {R : Type} (mul : R → R → R) (one x : R) (n : Nat) :
    Sail.realNpowSpec mul one x (n + 1) = mul (Sail.realNpowSpec mul one x n) x := rfl

end IsaWitness.ModelIface.ModelFacts.SailRealPow
