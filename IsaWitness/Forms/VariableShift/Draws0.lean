module
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VariableShift.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VariableShift.Asrv.drawsSafe_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Lsrv.drawsSafe_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Lslv.drawsSafe_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Rorv.drawsSafe_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
