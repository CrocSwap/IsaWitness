module
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.framesOk :
    Forms.MultiplySubLong.Umsubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MultiplySubLong.Smsubl.framesOk :
    Forms.MultiplySubLong.Smsubl.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
