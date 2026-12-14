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

theorem Forms.LoadStore.Ldtrsb.framesOk :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.framesOk :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmImm.framesOk :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldurb.framesOk :
    Forms.LoadStore.Ldurb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64bv.framesOk :
    Forms.LoadStore.St64bv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmPost.framesOk :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Stnp.framesOk :
    Forms.LoadStore.Stnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldursb.framesOk :
    Forms.LoadStore.Ldursb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAR.framesOk :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXP.framesOk :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.framesOk :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXRH.framesOk :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
