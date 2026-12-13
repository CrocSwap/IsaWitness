module
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Sve.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Sve.Cntd.raiseKinds_ok :
    Forms.Sve.Cntd.data.AllProgs
      (·.Raises Forms.Sve.Cntd.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
