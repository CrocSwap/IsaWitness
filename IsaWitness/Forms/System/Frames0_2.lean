module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Csdb.framesOk :
    Forms.System.Csdb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Clrbhb.framesOk :
    Forms.System.Clrbhb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Dsb.framesOk :
    Forms.System.Dsb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Dmb.framesOk :
    Forms.System.Dmb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.DsbNxs.framesOk :
    Forms.System.DsbNxs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.XpacHint.framesOk :
    Forms.System.XpacHint.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
