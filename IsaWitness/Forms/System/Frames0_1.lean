module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Sevl.framesOk :
    Forms.System.Sevl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Tsb.framesOk :
    Forms.System.Tsb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Smc.framesOk :
    Forms.System.Smc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Hlt.framesOk :
    Forms.System.Hlt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Yield.framesOk :
    Forms.System.Yield.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Autia.framesOk :
    Forms.System.Autia.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Svc.framesOk :
    Forms.System.Svc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Sb.framesOk :
    Forms.System.Sb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Wfi.framesOk :
    Forms.System.Wfi.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Chkfeat.framesOk :
    Forms.System.Chkfeat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Hint.framesOk :
    Forms.System.Hint.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Nop.framesOk :
    Forms.System.Nop.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
