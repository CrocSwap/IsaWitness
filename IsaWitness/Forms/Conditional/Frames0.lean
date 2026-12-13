module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.Conditional.update_frames

theorem Forms.Conditional.CcmpReg.framesOk :
    Forms.Conditional.CcmpReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmnImm.framesOk :
    Forms.Conditional.CcmnImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csinv.framesOk :
    Forms.Conditional.Csinv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csneg.framesOk :
    Forms.Conditional.Csneg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csinc.framesOk :
    Forms.Conditional.Csinc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csel.framesOk :
    Forms.Conditional.Csel.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmpImm.framesOk :
    Forms.Conditional.CcmpImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmnReg.framesOk :
    Forms.Conditional.CcmnReg.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
