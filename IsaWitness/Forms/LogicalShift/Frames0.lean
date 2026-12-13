module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.LogicalShift.frames

theorem Forms.LogicalShift.Orn.framesOk :
    Forms.LogicalShift.Orn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Eon.framesOk :
    Forms.LogicalShift.Eon.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Ands.framesOk :
    Forms.LogicalShift.Ands.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Bics.framesOk :
    Forms.LogicalShift.Bics.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Bic.framesOk :
    Forms.LogicalShift.Bic.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.And.framesOk :
    Forms.LogicalShift.And.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Eor.framesOk :
    Forms.LogicalShift.Eor.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Orr.framesOk :
    Forms.LogicalShift.Orr.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
