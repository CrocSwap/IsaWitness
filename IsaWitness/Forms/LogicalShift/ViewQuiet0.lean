module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LogicalShift.Orn.viewQuiet_ok :
    Forms.LogicalShift.Orn.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Eon.viewQuiet_ok :
    Forms.LogicalShift.Eon.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Ands.viewQuiet_ok :
    Forms.LogicalShift.Ands.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Bics.viewQuiet_ok :
    Forms.LogicalShift.Bics.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Bic.viewQuiet_ok :
    Forms.LogicalShift.Bic.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.And.viewQuiet_ok :
    Forms.LogicalShift.And.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Eor.viewQuiet_ok :
    Forms.LogicalShift.Eor.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Orr.viewQuiet_ok :
    Forms.LogicalShift.Orr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
