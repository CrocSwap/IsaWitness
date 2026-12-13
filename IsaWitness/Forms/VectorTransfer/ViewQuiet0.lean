module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorTransfer.InsGeneral.viewQuiet_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Umov.viewQuiet_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Tbl.viewQuiet_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Smov.viewQuiet_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.InsVector.viewQuiet_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupGeneral.viewQuiet_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupScalar.viewQuiet_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Tbx.viewQuiet_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupVector.viewQuiet_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
