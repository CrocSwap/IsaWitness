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

theorem Forms.LoadStore.Ordered.LDAPR.framesOk :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CAS.framesOk :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDARB.framesOk :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldurh.framesOk :
    Forms.LoadStore.Ldurh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDADDB.framesOk :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSET.framesOk :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLAR.framesOk :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmU.framesOk :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpPost.framesOk :
    Forms.LoadStore.StpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.framesOk :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmU.framesOk :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmU.framesOk :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
