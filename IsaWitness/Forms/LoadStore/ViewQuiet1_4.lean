module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ldursh.viewQuiet_ok :
    Forms.LoadStore.Ldursh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Sttrb.viewQuiet_ok :
    Forms.LoadStore.Sttrb.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.PrfmReg.viewQuiet_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.StrImmPre.viewQuiet_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdpswPre.viewQuiet_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrswImmPost.viewQuiet_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ldtrsw.viewQuiet_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.St64b.viewQuiet_ok :
    Forms.LoadStore.St64b.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Atomic.LDADD.viewQuiet_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.Ordered.STLRH.viewQuiet_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LoadStore.LdrhReg.viewQuiet_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
