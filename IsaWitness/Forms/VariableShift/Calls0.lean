module
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VariableShift.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VariableShift.Asrv.calls_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.Calls Forms.VariableShift.Asrv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Lsrv.calls_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.Calls Forms.VariableShift.Lsrv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Lslv.calls_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.Calls Forms.VariableShift.Lslv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Rorv.calls_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.Calls Forms.VariableShift.Rorv.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
