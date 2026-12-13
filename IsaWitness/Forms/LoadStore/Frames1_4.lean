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

theorem Forms.LoadStore.Ldursh.framesOk :
    Forms.LoadStore.Ldursh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttrb.framesOk :
    Forms.LoadStore.Sttrb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmReg.framesOk :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrImmPre.framesOk :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswPre.framesOk :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmPost.framesOk :
    Forms.LoadStore.LdrswImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrsw.framesOk :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64b.framesOk :
    Forms.LoadStore.St64b.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDADD.framesOk :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLRH.framesOk :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhReg.framesOk :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
