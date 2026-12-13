module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.LogicalImm.resultFrames

theorem Forms.LogicalImm.Eor.framesOk :
    Forms.LogicalImm.Eor.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.And.framesOk :
    Forms.LogicalImm.And.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.Orr.framesOk :
    Forms.LogicalImm.Orr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.Ands.framesOk :
    Forms.LogicalImm.Ands.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
