module
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Reversal.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Reversal.Rev32.framesOk :
    Forms.Reversal.Rev32.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rev16.framesOk :
    Forms.Reversal.Rev16.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rbit.framesOk :
    Forms.Reversal.Rbit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rev.framesOk :
    Forms.Reversal.Rev.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
