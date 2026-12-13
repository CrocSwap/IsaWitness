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

theorem Forms.VectorArithmetic.SqaddVector.framesOk :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrsraVector.framesOk :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.framesOk :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlVector.framesOk :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqaddScalar.framesOk :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqnegVector.framesOk :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.framesOk :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cls.framesOk :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddl.framesOk :
    Forms.VectorArithmetic.Uaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshrScalar.framesOk :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrhaddVector.framesOk :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smaxv.framesOk :
    Forms.VectorArithmetic.Smaxv.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
