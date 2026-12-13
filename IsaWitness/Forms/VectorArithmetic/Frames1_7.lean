module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.MlaVector.framesOk :
    Forms.VectorArithmetic.MlaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Raddhn.framesOk :
    Forms.VectorArithmetic.Raddhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.framesOk :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SliScalar.framesOk :
    Forms.VectorArithmetic.SliScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ssubl.framesOk :
    Forms.VectorArithmetic.Ssubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smmla.framesOk :
    Forms.VectorArithmetic.Smmla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddlp.framesOk :
    Forms.VectorArithmetic.Saddlp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmltZero.framesOk :
    Forms.VectorArithmetic.CmltZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.framesOk :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
