module
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.framesOk :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpOrdered.Ldapur.framesOk :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
