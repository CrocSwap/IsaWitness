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

theorem Forms.VectorArithmetic.UmlslElement.framesOk :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uadalp.framesOk :
    Forms.VectorArithmetic.Uadalp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlsElement.framesOk :
    Forms.VectorArithmetic.MlsElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SubScalar.framesOk :
    Forms.VectorArithmetic.SubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SminVector.framesOk :
    Forms.VectorArithmetic.SminVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshrScalar.framesOk :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Umaxv.framesOk :
    Forms.VectorArithmetic.Umaxv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.framesOk :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ummla.framesOk :
    Forms.VectorArithmetic.Ummla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Clz.framesOk :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sadalp.framesOk :
    Forms.VectorArithmetic.Sadalp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SdotElement.framesOk :
    Forms.VectorArithmetic.SdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
