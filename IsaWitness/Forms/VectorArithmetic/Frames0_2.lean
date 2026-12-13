module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SliVector.framesOk :
    Forms.VectorArithmetic.SliVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Subhn.framesOk :
    Forms.VectorArithmetic.Subhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabdVector.framesOk :
    Forms.VectorArithmetic.SabdVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UminVector.framesOk :
    Forms.VectorArithmetic.UminVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Shrn.framesOk :
    Forms.VectorArithmetic.Shrn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmaxVector.framesOk :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.framesOk :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqabsVector.framesOk :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlalElement.framesOk :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.framesOk :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabdlVector.framesOk :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.framesOk :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
