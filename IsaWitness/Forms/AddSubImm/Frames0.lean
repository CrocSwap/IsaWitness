module
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.AddSubImm.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.AddSubImm.result_frames

theorem Forms.AddSubImm.Sub.framesOk :
    Forms.AddSubImm.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Add.framesOk :
    Forms.AddSubImm.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Adds.framesOk :
    Forms.AddSubImm.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Subs.framesOk :
    Forms.AddSubImm.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
