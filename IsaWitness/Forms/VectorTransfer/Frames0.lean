module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorTransfer.InsGeneral.framesOk :
    Forms.VectorTransfer.InsGeneral.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Umov.framesOk :
    Forms.VectorTransfer.Umov.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Tbl.framesOk :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Smov.framesOk :
    Forms.VectorTransfer.Smov.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.InsVector.framesOk :
    Forms.VectorTransfer.InsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupGeneral.framesOk :
    Forms.VectorTransfer.DupGeneral.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupScalar.framesOk :
    Forms.VectorTransfer.DupScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Tbx.framesOk :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupVector.framesOk :
    Forms.VectorTransfer.DupVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
