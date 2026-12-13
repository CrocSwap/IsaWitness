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

theorem Forms.VectorArithmetic.AddpVector.framesOk :
    Forms.VectorArithmetic.AddpVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabaVector.framesOk :
    Forms.VectorArithmetic.UabaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsqaddVector.framesOk :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtnVector.framesOk :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlslVector.framesOk :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshlScalar.framesOk :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rsubhn.framesOk :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rbit.framesOk :
    Forms.VectorArithmetic.Rbit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqsubScalar.framesOk :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.framesOk :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Addhn.framesOk :
    Forms.VectorArithmetic.Addhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlaElement.framesOk :
    Forms.VectorArithmetic.MlaElement.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
