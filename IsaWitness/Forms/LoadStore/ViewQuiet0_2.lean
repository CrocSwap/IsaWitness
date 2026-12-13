module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ordered.LDAPR.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.CAS.viewQuiet_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDARB.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ldurh.viewQuiet_ok :
    Forms.LoadStore.Ldurh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDADDB.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDSET.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDLAR.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrhImmU.viewQuiet_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StpPost.viewQuiet_ok :
    Forms.LoadStore.StpPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrsbImmU.viewQuiet_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrshImmU.viewQuiet_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
