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

theorem Forms.LoadStore.Ldursw.framesOk :
    Forms.LoadStore.Ldursw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpOffset.framesOk :
    Forms.LoadStore.StpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Prfum.framesOk :
    Forms.LoadStore.Prfum.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.framesOk :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmLit.framesOk :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.framesOk :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWP.framesOk :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.framesOk :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.framesOk :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.framesOk :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPP.framesOk :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXR.framesOk :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
