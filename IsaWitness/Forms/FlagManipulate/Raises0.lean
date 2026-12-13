module
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.FlagManipulate.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.FlagManipulate.Cfinv.raiseKinds_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs
      (·.Raises Forms.FlagManipulate.Cfinv.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Setf.raiseKinds_ok :
    Forms.FlagManipulate.Setf.data.AllProgs
      (·.Raises Forms.FlagManipulate.Setf.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Xaflag.raiseKinds_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.Raises Forms.FlagManipulate.Xaflag.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Axflag.raiseKinds_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.Raises Forms.FlagManipulate.Axflag.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Rmif.raiseKinds_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs
      (·.Raises Forms.FlagManipulate.Rmif.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
