module
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VariableShift.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VariableShift.Asrv.writes_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.Writes Forms.VariableShift.Asrv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Lsrv.writes_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.Writes Forms.VariableShift.Lsrv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Lslv.writes_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.Writes Forms.VariableShift.Lslv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Rorv.writes_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.Writes Forms.VariableShift.Rorv.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
