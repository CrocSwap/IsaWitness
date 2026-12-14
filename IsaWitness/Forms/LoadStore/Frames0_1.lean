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

theorem Forms.LoadStore.StrImmU.framesOk :
    Forms.LoadStore.StrImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.framesOk :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmPost.framesOk :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmU.framesOk :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpOffset.framesOk :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.framesOk :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswLit.framesOk :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbReg.framesOk :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttr.framesOk :
    Forms.LoadStore.Sttr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CASH.framesOk :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpPre.framesOk :
    Forms.LoadStore.StpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDARH.framesOk :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
