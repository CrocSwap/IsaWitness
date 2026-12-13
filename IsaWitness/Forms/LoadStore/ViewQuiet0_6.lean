module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Atomic.LDEORH.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Sturh.viewQuiet_ok :
    Forms.LoadStore.Sturh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrswReg.viewQuiet_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ldtrh.viewQuiet_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDLARH.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.STXRB.viewQuiet_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Sturb.viewQuiet_ok :
    Forms.LoadStore.Sturb.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrbReg.viewQuiet_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.STXP.viewQuiet_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdpswOffset.viewQuiet_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.STLXR.viewQuiet_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
