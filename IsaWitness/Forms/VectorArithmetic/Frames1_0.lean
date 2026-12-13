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

theorem Forms.VectorArithmetic.SmlalVector.framesOk :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqaddScalar.framesOk :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmullVector.framesOk :
    Forms.VectorArithmetic.SmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqabsScalar.framesOk :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.framesOk :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.framesOk :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshlVector.framesOk :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AddpScalar.framesOk :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usubw.framesOk :
    Forms.VectorArithmetic.Usubw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UhsubVector.framesOk :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SudotElement.framesOk :
    Forms.VectorArithmetic.SudotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
