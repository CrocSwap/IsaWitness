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

theorem Forms.VectorArithmetic.SqdmullVector.framesOk :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqsubScalar.framesOk :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrunVector.framesOk :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.framesOk :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SriVector.framesOk :
    Forms.VectorArithmetic.SriVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmullVector.framesOk :
    Forms.VectorArithmetic.UmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshlScalar.framesOk :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrsraScalar.framesOk :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.framesOk :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddlv.framesOk :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
