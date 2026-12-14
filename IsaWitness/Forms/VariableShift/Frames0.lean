module
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VariableShift.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VariableShift.Asrv.framesOk :
    Forms.VariableShift.Asrv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Lsrv.framesOk :
    Forms.VariableShift.Lsrv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Lslv.framesOk :
    Forms.VariableShift.Lslv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Rorv.framesOk :
    Forms.VariableShift.Rorv.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
