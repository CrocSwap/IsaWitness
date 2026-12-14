module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.framesOk :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.StrPre.framesOk :
    Forms.SimdFpImmediate.StrPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.LdrPre.framesOk :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.LdrPost.framesOk :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.StrPost.framesOk :
    Forms.SimdFpImmediate.StrPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.Stur.framesOk :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
