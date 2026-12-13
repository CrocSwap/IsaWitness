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

theorem Forms.VectorArithmetic.SrshrScalar.framesOk :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsdotVector.framesOk :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Umaxp.framesOk :
    Forms.VectorArithmetic.Umaxp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlalVector.framesOk :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.framesOk :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
