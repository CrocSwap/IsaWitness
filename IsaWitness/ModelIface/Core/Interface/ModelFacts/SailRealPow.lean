module
public import Sail
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow ([F], ct-1 C9)

Forms' real-power lemmas (v10 `Forms/ScalarFP/FiniteOperands`, `ConvertValue`) rewrite with the
model's `Sail.SailReal.npow_eq_spec` and unfold `Sail.realNpowSpec`. Under C9 they cite these
Core names instead: the two defining equations of `realNpowSpec` (rfl), and `npow_eq_spec`,
Sail's own theorem re-exported as is (like the Laws re-exports). It is a closed theorem, not a
class field, because tactic-built FP form data uses it (ct-1, 12:11Z).
-/
set_option autoImplicit false

namespace IsaWitness.ModelIface.ModelFacts.SailRealPow

theorem realNpowSpec_zero {R : Type} (mul : R → R → R) (one x : R) :
    Sail.realNpowSpec mul one x 0 = one := rfl

theorem realNpowSpec_succ {R : Type} (mul : R → R → R) (one x : R) (n : Nat) :
    Sail.realNpowSpec mul one x (n + 1) = mul (Sail.realNpowSpec mul one x n) x := rfl

/-- The model's `Sail.SailReal.npow_eq_spec`, re-exported. -/
theorem npow_eq_spec {R : Type} [Sail.SailReal R] (x : R) (n : Nat) :
    Sail.SailReal.npow x n = Sail.realNpowSpec Sail.SailReal.mul Sail.SailReal.one x n :=
  Sail.SailReal.npow_eq_spec x n

end IsaWitness.ModelIface.ModelFacts.SailRealPow
