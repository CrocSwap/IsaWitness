module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.Branch.TBZ.viewQuiet_ok :
    Forms.Branch.TBZ.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.GCSB.viewQuiet_ok :
    Forms.Branch.GCSB.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BRA.viewQuiet_ok :
    Forms.Branch.BRA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BTI.viewQuiet_ok :
    Forms.Branch.BTI.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BCCond.viewQuiet_ok :
    Forms.Branch.BCCond.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.DRPS.viewQuiet_ok :
    Forms.Branch.DRPS.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BLR.viewQuiet_ok :
    Forms.Branch.BLR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
