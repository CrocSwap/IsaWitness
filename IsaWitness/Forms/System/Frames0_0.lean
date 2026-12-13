module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.PacibHint.framesOk :
    Forms.System.PacibHint.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Autib.framesOk :
    Forms.System.Autib.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Wfe.framesOk :
    Forms.System.Wfe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Sev.framesOk :
    Forms.System.Sev.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Udf.framesOk :
    Forms.System.Udf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Psb.framesOk :
    Forms.System.Psb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Brk.framesOk :
    Forms.System.Brk.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Isb.framesOk :
    Forms.System.Isb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.PaciaHint.framesOk :
    Forms.System.PaciaHint.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Hvc.framesOk :
    Forms.System.Hvc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Esb.framesOk :
    Forms.System.Esb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.System.Dgh.framesOk :
    Forms.System.Dgh.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
