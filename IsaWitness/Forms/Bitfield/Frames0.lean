module
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Bitfield.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.Bitfield.resultFrames

theorem Forms.Bitfield.Bfm.framesOk :
    Forms.Bitfield.Bfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Bitfield.Sbfm.framesOk :
    Forms.Bitfield.Sbfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Bitfield.Ubfm.framesOk :
    Forms.Bitfield.Ubfm.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
