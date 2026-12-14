module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqsubVector.framesOk :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.framesOk :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrsraScalar.framesOk :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.framesOk :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeReg.framesOk :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SsraScalar.framesOk :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sminp.framesOk :
    Forms.VectorArithmetic.Sminp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.NegVector.framesOk :
    Forms.VectorArithmetic.NegVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.framesOk :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.framesOk :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
