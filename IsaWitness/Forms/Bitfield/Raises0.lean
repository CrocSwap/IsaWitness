module
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Bitfield.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Bitfield.Bfm.raiseKinds_ok :
    Forms.Bitfield.Bfm.data.AllProgs
      (·.Raises Forms.Bitfield.Bfm.data.raiseKinds) := by
  rk_walk

theorem Forms.Bitfield.Sbfm.raiseKinds_ok :
    Forms.Bitfield.Sbfm.data.AllProgs
      (·.Raises Forms.Bitfield.Sbfm.data.raiseKinds) := by
  rk_walk

theorem Forms.Bitfield.Ubfm.raiseKinds_ok :
    Forms.Bitfield.Ubfm.data.AllProgs
      (·.Raises Forms.Bitfield.Ubfm.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
