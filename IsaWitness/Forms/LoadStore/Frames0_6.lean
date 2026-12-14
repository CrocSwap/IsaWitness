module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Atomic.LDEORH.framesOk :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sturh.framesOk :
    Forms.LoadStore.Sturh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswReg.framesOk :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrh.framesOk :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLARH.framesOk :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXRB.framesOk :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sturb.framesOk :
    Forms.LoadStore.Sturb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbReg.framesOk :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXP.framesOk :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswOffset.framesOk :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.framesOk :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXR.framesOk :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
