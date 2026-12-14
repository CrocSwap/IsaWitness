module
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.AddSubShift.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.AddSubShift.result_frames

theorem Forms.AddSubShift.Add.framesOk :
    Forms.AddSubShift.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Adds.framesOk :
    Forms.AddSubShift.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Sub.framesOk :
    Forms.AddSubShift.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Subs.framesOk :
    Forms.AddSubShift.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
