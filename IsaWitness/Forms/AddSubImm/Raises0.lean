module
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.AddSubImm.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubImm.Sub.raiseKinds_ok :
    Forms.AddSubImm.Sub.data.AllProgs
      (·.Raises Forms.AddSubImm.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Sub.raises_ok :
    Forms.AddSubImm.Sub.data.raises = false →
      Forms.AddSubImm.Sub.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Add.raiseKinds_ok :
    Forms.AddSubImm.Add.data.AllProgs
      (·.Raises Forms.AddSubImm.Add.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Add.raises_ok :
    Forms.AddSubImm.Add.data.raises = false →
      Forms.AddSubImm.Add.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Adds.raiseKinds_ok :
    Forms.AddSubImm.Adds.data.AllProgs
      (·.Raises Forms.AddSubImm.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Adds.raises_ok :
    Forms.AddSubImm.Adds.data.raises = false →
      Forms.AddSubImm.Adds.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Subs.raiseKinds_ok :
    Forms.AddSubImm.Subs.data.AllProgs
      (·.Raises Forms.AddSubImm.Subs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Subs.raises_ok :
    Forms.AddSubImm.Subs.data.raises = false →
      Forms.AddSubImm.Subs.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
