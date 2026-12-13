module
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpUnsigned.Ldr.framesOk :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpUnsigned.Str.framesOk :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
