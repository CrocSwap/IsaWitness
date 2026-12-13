module
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpRegister.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpRegister.Ldr.raiseKinds_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs
      (·.Raises Forms.SimdFpRegister.Ldr.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpRegister.Str.raiseKinds_ok :
    Forms.SimdFpRegister.Str.data.AllProgs
      (·.Raises Forms.SimdFpRegister.Str.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
