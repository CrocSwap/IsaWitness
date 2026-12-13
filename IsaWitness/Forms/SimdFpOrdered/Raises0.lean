module
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.raiseKinds_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs
      (·.Raises Forms.SimdFpOrdered.Stlur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpOrdered.Ldapur.raiseKinds_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs
      (·.Raises Forms.SimdFpOrdered.Ldapur.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
