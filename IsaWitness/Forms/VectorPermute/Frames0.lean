module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorPermute.Zip1.framesOk :
    Forms.VectorPermute.Zip1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Trn2.framesOk :
    Forms.VectorPermute.Trn2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Trn1.framesOk :
    Forms.VectorPermute.Trn1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Uzp1.framesOk :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Zip2.framesOk :
    Forms.VectorPermute.Zip2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Ext.framesOk :
    Forms.VectorPermute.Ext.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Uzp2.framesOk :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
