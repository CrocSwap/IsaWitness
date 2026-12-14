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

theorem Forms.LoadStore.Atomic.LDADDH.framesOk :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmPre.framesOk :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.framesOk :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrb.framesOk :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmPre.framesOk :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSETH.framesOk :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.framesOk :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.framesOk :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.framesOk :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshReg.framesOk :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.framesOk :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrLit.framesOk :
    Forms.LoadStore.LdrLit.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
