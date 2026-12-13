module
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.SubtractPointer.frames

theorem Forms.SubtractPointer.Subps.framesOk :
    Forms.SubtractPointer.Subps.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SubtractPointer.Subp.framesOk :
    Forms.SubtractPointer.Subp.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
