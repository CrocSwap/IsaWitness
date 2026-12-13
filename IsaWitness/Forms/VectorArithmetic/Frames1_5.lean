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

theorem Forms.VectorArithmetic.UdotVector.framesOk :
    Forms.VectorArithmetic.UdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.framesOk :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.PmulVector.framesOk :
    Forms.VectorArithmetic.PmulVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.framesOk :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.framesOk :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlVector.framesOk :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmhi.framesOk :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtunVector.framesOk :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AddVector.framesOk :
    Forms.VectorArithmetic.AddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabdlVector.framesOk :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlslVector.framesOk :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
