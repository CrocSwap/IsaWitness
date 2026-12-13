module
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpUnsigned.Ldr.raiseKinds_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs
      (·.Raises Forms.SimdFpUnsigned.Ldr.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpUnsigned.Str.raiseKinds_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs
      (·.Raises Forms.SimdFpUnsigned.Str.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
