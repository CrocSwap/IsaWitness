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

theorem Forms.VectorArithmetic.Uminv.framesOk :
    Forms.VectorArithmetic.Uminv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmtst.framesOk :
    Forms.VectorArithmetic.Cmtst.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.framesOk :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SubVector.framesOk :
    Forms.VectorArithmetic.SubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AbsScalar.framesOk :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshlScalar.framesOk :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uminp.framesOk :
    Forms.VectorArithmetic.Uminp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshlVector.framesOk :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.framesOk :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsraScalar.framesOk :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmhiScalar.framesOk :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtReg.framesOk :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
