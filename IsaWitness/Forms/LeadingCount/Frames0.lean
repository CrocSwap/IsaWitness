module
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.LeadingCount.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LeadingCount.Clz.framesOk :
    Forms.LeadingCount.Clz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LeadingCount.Cls.framesOk :
    Forms.LeadingCount.Cls.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
