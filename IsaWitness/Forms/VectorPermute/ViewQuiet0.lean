module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorPermute.Zip1.viewQuiet_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Trn2.viewQuiet_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Trn1.viewQuiet_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Uzp1.viewQuiet_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Zip2.viewQuiet_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Ext.viewQuiet_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Uzp2.viewQuiet_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
