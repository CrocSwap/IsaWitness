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

theorem Forms.VectorArithmetic.Urecpe.framesOk :
    Forms.VectorArithmetic.Urecpe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshrnVector.framesOk :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlScalar.framesOk :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.framesOk :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SdotVector.framesOk :
    Forms.VectorArithmetic.SdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqZero.framesOk :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqnegScalar.framesOk :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqsubVector.framesOk :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.framesOk :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SsraVector.framesOk :
    Forms.VectorArithmetic.SsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtZero.framesOk :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmullElement.framesOk :
    Forms.VectorArithmetic.UmullElement.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
