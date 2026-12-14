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

theorem Forms.VectorArithmetic.SqrdmlshElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.framesOk :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smaxp.framesOk :
    Forms.VectorArithmetic.Smaxp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Shll.framesOk :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshlVector.framesOk :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqaddVector.framesOk :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshlScalar.framesOk :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddlp.framesOk :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Addv.framesOk :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usubl.framesOk :
    Forms.VectorArithmetic.Usubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmhs.framesOk :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabalVector.framesOk :
    Forms.VectorArithmetic.UabalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
