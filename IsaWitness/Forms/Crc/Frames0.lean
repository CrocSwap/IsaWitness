module
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Crc.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crc.Crc32c.framesOk :
    Forms.Crc.Crc32c.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crc.Crc32.framesOk :
    Forms.Crc.Crc32.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
