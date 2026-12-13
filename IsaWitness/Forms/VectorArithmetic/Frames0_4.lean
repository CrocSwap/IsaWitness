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

theorem Forms.VectorArithmetic.CmhsScalar.framesOk :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.framesOk :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AbsVector.framesOk :
    Forms.VectorArithmetic.AbsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.framesOk :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cnt.framesOk :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.framesOk :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshrScalar.framesOk :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlslElement.framesOk :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sshll.framesOk :
    Forms.VectorArithmetic.Sshll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlalElement.framesOk :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.framesOk :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
