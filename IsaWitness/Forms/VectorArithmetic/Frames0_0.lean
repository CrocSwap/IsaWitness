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

theorem Forms.VectorArithmetic.UsdotElement.framesOk :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrnVector.framesOk :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ushl.framesOk :
    Forms.VectorArithmetic.Ushl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlScalar.framesOk :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshrVector.framesOk :
    Forms.VectorArithmetic.SshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabdVector.framesOk :
    Forms.VectorArithmetic.UabdVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.framesOk :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.framesOk :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddl.framesOk :
    Forms.VectorArithmetic.Saddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ssubw.framesOk :
    Forms.VectorArithmetic.Ssubw.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
