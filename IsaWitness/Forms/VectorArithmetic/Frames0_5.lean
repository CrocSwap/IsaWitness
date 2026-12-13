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

theorem Forms.VectorArithmetic.SabalVector.framesOk :
    Forms.VectorArithmetic.SabalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.framesOk :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rshrn.framesOk :
    Forms.VectorArithmetic.Rshrn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeZero.framesOk :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev64.framesOk :
    Forms.VectorArithmetic.Rev64.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ushll.framesOk :
    Forms.VectorArithmetic.Ushll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev16.framesOk :
    Forms.VectorArithmetic.Rev16.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsraVector.framesOk :
    Forms.VectorArithmetic.UsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqxtnVector.framesOk :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshrVector.framesOk :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SriScalar.framesOk :
    Forms.VectorArithmetic.SriScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
