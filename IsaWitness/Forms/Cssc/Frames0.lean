module
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Cssc.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Cssc.Umin.framesOk :
    Forms.Cssc.Umin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Smax.framesOk :
    Forms.Cssc.Smax.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Smin.framesOk :
    Forms.Cssc.Smin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Abs.framesOk :
    Forms.Cssc.Abs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Cnt.framesOk :
    Forms.Cssc.Cnt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Ctz.framesOk :
    Forms.Cssc.Ctz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Umax.framesOk :
    Forms.Cssc.Umax.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
