module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Rprfm.viewQuiet_ok :
    Forms.LoadStore.Rprfm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDEORB.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrhImmPost.viewQuiet_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrshImmPost.viewQuiet_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdpPre.viewQuiet_ok :
    Forms.LoadStore.LdpPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.STLXP.viewQuiet_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDUMINB.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDLARB.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.SWPB.viewQuiet_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.STLURB.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrhImmU.viewQuiet_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
