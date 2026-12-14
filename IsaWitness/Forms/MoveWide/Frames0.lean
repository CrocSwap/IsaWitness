module
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.MoveWide.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.MoveWide.write_frames

theorem Forms.MoveWide.Movz.framesOk :
    Forms.MoveWide.Movz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MoveWide.Movk.framesOk :
    Forms.MoveWide.Movk.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MoveWide.Movn.framesOk :
    Forms.MoveWide.Movn.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
