module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LogicalImm.Eor.viewQuiet_ok :
    Forms.LogicalImm.Eor.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalImm.And.viewQuiet_ok :
    Forms.LogicalImm.And.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalImm.Orr.viewQuiet_ok :
    Forms.LogicalImm.Orr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalImm.Ands.viewQuiet_ok :
    Forms.LogicalImm.Ands.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
