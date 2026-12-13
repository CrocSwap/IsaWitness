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

theorem Forms.LoadStore.Ordered.STLURH.framesOk :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrReg.framesOk :
    Forms.LoadStore.LdrReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmPost.framesOk :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.framesOk :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLRB.framesOk :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmU.framesOk :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldnp.framesOk :
    Forms.LoadStore.Ldnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.framesOk :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.framesOk :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmPre.framesOk :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmPost.framesOk :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.framesOk :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
