module
public import IsaWitness.Forms.Extract.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Extract.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Extract.Extr.raiseKinds_ok :
    Forms.Extract.Extr.data.AllProgs
      (·.Raises Forms.Extract.Extr.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
