module
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpLiteral.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpLiteral.raiseKinds_ok :
    Forms.SimdFpLiteral.data.AllProgs
      (·.Raises Forms.SimdFpLiteral.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
