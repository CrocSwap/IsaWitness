module
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.AddSubExtend.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubExtend.Sub.raiseKinds_ok :
    Forms.AddSubExtend.Sub.data.AllProgs
      (·.Raises Forms.AddSubExtend.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Subs.raiseKinds_ok :
    Forms.AddSubExtend.Subs.data.AllProgs
      (·.Raises Forms.AddSubExtend.Subs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Adds.raiseKinds_ok :
    Forms.AddSubExtend.Adds.data.AllProgs
      (·.Raises Forms.AddSubExtend.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Add.raiseKinds_ok :
    Forms.AddSubExtend.Add.data.AllProgs
      (·.Raises Forms.AddSubExtend.Add.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
