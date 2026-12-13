module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Rprfm.framesOk :
    Forms.LoadStore.Rprfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDEORB.framesOk :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmPost.framesOk :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmPost.framesOk :
    Forms.LoadStore.LdrshImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpPre.framesOk :
    Forms.LoadStore.LdpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXP.framesOk :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.framesOk :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.framesOk :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLARB.framesOk :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPB.framesOk :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLURB.framesOk :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmU.framesOk :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
