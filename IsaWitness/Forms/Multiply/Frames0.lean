module
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Multiply.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.Multiply.resultFrames

theorem Forms.Multiply.Madd.framesOk :
    Forms.Multiply.Madd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Umaddl.framesOk :
    Forms.Multiply.Umaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Smaddl.framesOk :
    Forms.Multiply.Smaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Umulh.framesOk :
    Forms.Multiply.Umulh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Smulh.framesOk :
    Forms.Multiply.Smulh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Msub.framesOk :
    Forms.Multiply.Msub.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
