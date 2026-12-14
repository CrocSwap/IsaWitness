module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.Branch.B.framesOk :
    Forms.Branch.B.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.ERETA.framesOk :
    Forms.Branch.ERETA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.RETA.framesOk :
    Forms.Branch.RETA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BL.framesOk :
    Forms.Branch.BL.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BLRA.framesOk :
    Forms.Branch.BLRA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.TBNZ.framesOk :
    Forms.Branch.TBNZ.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.CBNZ.framesOk :
    Forms.Branch.CBNZ.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.ERET.framesOk :
    Forms.Branch.ERET.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BR.framesOk :
    Forms.Branch.BR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.CBZ.framesOk :
    Forms.Branch.CBZ.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.BCond.framesOk :
    Forms.Branch.BCond.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Branch.RET.framesOk :
    Forms.Branch.RET.data.AllProgs (·.FramesOK) := by
  fk_walk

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
