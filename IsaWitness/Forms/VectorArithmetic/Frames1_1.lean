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

theorem Forms.VectorArithmetic.SqshlImmediateVector.framesOk :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ursqrte.framesOk :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShsubVector.framesOk :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.framesOk :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SuqaddVector.framesOk :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Xtn.framesOk :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.framesOk :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddw.framesOk :
    Forms.VectorArithmetic.Uaddw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usmmla.framesOk :
    Forms.VectorArithmetic.Usmmla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UhaddVector.framesOk :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshrVector.framesOk :
    Forms.VectorArithmetic.UshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.NegScalar.framesOk :
    Forms.VectorArithmetic.NegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
