module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.TBZ.framesOk :
    Forms.Branch.TBZ.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.GCSB.framesOk :
    Forms.Branch.GCSB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BRA.framesOk :
    Forms.Branch.BRA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BTI.framesOk :
    Forms.Branch.BTI.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BCCond.framesOk :
    Forms.Branch.BCCond.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.DRPS.framesOk :
    Forms.Branch.DRPS.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BLR.framesOk :
    Forms.Branch.BLR.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
