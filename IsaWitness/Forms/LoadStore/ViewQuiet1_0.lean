module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ordered.STLLRH.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.viewQuiet_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrsbImmPre.viewQuiet_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDCLRB.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Sttrh.viewQuiet_ok :
    Forms.LoadStore.Sttrh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrhReg.viewQuiet_ok :
    Forms.LoadStore.StrhReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrbImmPost.viewQuiet_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.viewQuiet_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrbReg.viewQuiet_ok :
    Forms.LoadStore.StrbReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDCLR.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.STLLR.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
