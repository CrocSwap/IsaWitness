module
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Crc.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crc.Crc32c.raiseKinds_ok :
    Forms.Crc.Crc32c.data.AllProgs
      (·.Raises Forms.Crc.Crc32c.data.raiseKinds) := by
  rk_walk

theorem Forms.Crc.Crc32.raiseKinds_ok :
    Forms.Crc.Crc32.data.AllProgs
      (·.Raises Forms.Crc.Crc32.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
