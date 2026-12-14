module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! Coalesced ViewQuiet facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.Branch.B.viewQuiet_ok :
    Forms.Branch.B.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.ERETA.viewQuiet_ok :
    Forms.Branch.ERETA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.RETA.viewQuiet_ok :
    Forms.Branch.RETA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BL.viewQuiet_ok :
    Forms.Branch.BL.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BLRA.viewQuiet_ok :
    Forms.Branch.BLRA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.TBNZ.viewQuiet_ok :
    Forms.Branch.TBNZ.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.CBNZ.viewQuiet_ok :
    Forms.Branch.CBNZ.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.ERET.viewQuiet_ok :
    Forms.Branch.ERET.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BR.viewQuiet_ok :
    Forms.Branch.BR.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.CBZ.viewQuiet_ok :
    Forms.Branch.CBZ.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.BCond.viewQuiet_ok :
    Forms.Branch.BCond.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Branch.RET.viewQuiet_ok :
    Forms.Branch.RET.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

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
