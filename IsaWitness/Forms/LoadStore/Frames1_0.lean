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

theorem Forms.LoadStore.Ordered.STLLRH.framesOk :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.framesOk :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.framesOk :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmPre.framesOk :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.framesOk :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttrh.framesOk :
    Forms.LoadStore.Sttrh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhReg.framesOk :
    Forms.LoadStore.StrhReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmPost.framesOk :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.framesOk :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbReg.framesOk :
    Forms.LoadStore.StrbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLR.framesOk :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLLR.framesOk :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
