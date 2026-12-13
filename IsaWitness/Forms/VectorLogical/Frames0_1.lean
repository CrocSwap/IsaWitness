module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.FmovImmediate.framesOk :
    Forms.VectorLogical.FmovImmediate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.framesOk :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.OrrImm.framesOk :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
