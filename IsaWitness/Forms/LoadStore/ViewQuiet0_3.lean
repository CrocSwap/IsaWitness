module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ordered.STLURH.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrReg.viewQuiet_ok :
    Forms.LoadStore.LdrReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrhImmPost.viewQuiet_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.viewQuiet_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.STLRB.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrbImmU.viewQuiet_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ldnp.viewQuiet_ok :
    Forms.LoadStore.Ldnp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDCLRH.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDSMINH.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrImmPre.viewQuiet_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrImmPost.viewQuiet_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.STLXRH.viewQuiet_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
