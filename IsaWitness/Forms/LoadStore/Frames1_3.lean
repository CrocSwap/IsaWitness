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

theorem Forms.LoadStore.Atomic.LDSETP.framesOk :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ld64b.framesOk :
    Forms.LoadStore.Ld64b.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmPre.framesOk :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmU.framesOk :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.framesOk :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CASB.framesOk :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmPre.framesOk :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64bv0.framesOk :
    Forms.LoadStore.St64bv0.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.framesOk :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswPost.framesOk :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLUR.framesOk :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLLRB.framesOk :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
