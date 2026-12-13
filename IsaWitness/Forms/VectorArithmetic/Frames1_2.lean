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

theorem Forms.VectorArithmetic.SuqaddScalar.framesOk :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlsVector.framesOk :
    Forms.VectorArithmetic.MlsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.framesOk :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sminv.framesOk :
    Forms.VectorArithmetic.Sminv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UdotElement.framesOk :
    Forms.VectorArithmetic.UdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshlVector.framesOk :
    Forms.VectorArithmetic.SshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.framesOk :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.framesOk :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddlv.framesOk :
    Forms.VectorArithmetic.Saddlv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.framesOk :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev32.framesOk :
    Forms.VectorArithmetic.Rev32.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshrVector.framesOk :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
