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

theorem Forms.VectorArithmetic.SmullElement.framesOk :
    Forms.VectorArithmetic.SmullElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.framesOk :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrhaddVector.framesOk :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.framesOk :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MulVector.framesOk :
    Forms.VectorArithmetic.MulVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShaddVector.framesOk :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShlScalar.framesOk :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabaVector.framesOk :
    Forms.VectorArithmetic.SabaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MulElement.framesOk :
    Forms.VectorArithmetic.MulElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmaxVector.framesOk :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmleZero.framesOk :
    Forms.VectorArithmetic.CmleZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrsraVector.framesOk :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
