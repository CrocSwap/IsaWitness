module
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.AddSubShift.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubShift.Add.raiseKinds_ok :
    Forms.AddSubShift.Add.data.AllProgs
      (·.Raises Forms.AddSubShift.Add.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Adds.raiseKinds_ok :
    Forms.AddSubShift.Adds.data.AllProgs
      (·.Raises Forms.AddSubShift.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Sub.raiseKinds_ok :
    Forms.AddSubShift.Sub.data.AllProgs
      (·.Raises Forms.AddSubShift.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Subs.raiseKinds_ok :
    Forms.AddSubShift.Subs.data.AllProgs
      (·.Raises Forms.AddSubShift.Subs.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
