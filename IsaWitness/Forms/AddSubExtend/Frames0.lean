module
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.AddSubExtend.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.AddSubExtend.frames

theorem Forms.AddSubExtend.Sub.framesOk :
    Forms.AddSubExtend.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Subs.framesOk :
    Forms.AddSubExtend.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Adds.framesOk :
    Forms.AddSubExtend.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Add.framesOk :
    Forms.AddSubExtend.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
