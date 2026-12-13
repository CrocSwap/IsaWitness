module
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VariableShift.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VariableShift.Asrv.raiseKinds_ok :
    Forms.VariableShift.Asrv.data.AllProgs
      (·.Raises Forms.VariableShift.Asrv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Asrv.raises_ok :
    Forms.VariableShift.Asrv.data.raises = false →
      Forms.VariableShift.Asrv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Lsrv.raiseKinds_ok :
    Forms.VariableShift.Lsrv.data.AllProgs
      (·.Raises Forms.VariableShift.Lsrv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Lsrv.raises_ok :
    Forms.VariableShift.Lsrv.data.raises = false →
      Forms.VariableShift.Lsrv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Lslv.raiseKinds_ok :
    Forms.VariableShift.Lslv.data.AllProgs
      (·.Raises Forms.VariableShift.Lslv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Lslv.raises_ok :
    Forms.VariableShift.Lslv.data.raises = false →
      Forms.VariableShift.Lslv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Rorv.raiseKinds_ok :
    Forms.VariableShift.Rorv.data.AllProgs
      (·.Raises Forms.VariableShift.Rorv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Rorv.raises_ok :
    Forms.VariableShift.Rorv.data.raises = false →
      Forms.VariableShift.Rorv.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
