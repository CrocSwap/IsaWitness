module
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdFpRegister.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpRegister.Ldr.framesOk :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpRegister.Str.framesOk :
    Forms.SimdFpRegister.Str.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
