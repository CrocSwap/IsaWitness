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

theorem Forms.LoadStore.Ordered.LDAPURSH.framesOk :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXR.framesOk :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPH.framesOk :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDEOR.framesOk :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrsh.framesOk :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrImmPost.framesOk :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.framesOk :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldra.framesOk :
    Forms.LoadStore.Ldra.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.framesOk :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
