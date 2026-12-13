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

theorem Forms.LoadStore.Stur.framesOk :
    Forms.LoadStore.Stur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldur.framesOk :
    Forms.LoadStore.Ldur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSETB.framesOk :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtr.framesOk :
    Forms.LoadStore.Ldtr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.framesOk :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpPost.framesOk :
    Forms.LoadStore.LdpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmPre.framesOk :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLR.framesOk :
    Forms.LoadStore.Ordered.STLR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmU.framesOk :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.framesOk :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmPre.framesOk :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrReg.framesOk :
    Forms.LoadStore.StrReg.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
