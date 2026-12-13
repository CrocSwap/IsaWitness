module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.IntegerPac.Pacga.viewQuiet_ok :
    Forms.IntegerPac.Pacga.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Pacib.viewQuiet_ok :
    Forms.IntegerPac.Pacib.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Xpac.viewQuiet_ok :
    Forms.IntegerPac.Xpac.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Autia.viewQuiet_ok :
    Forms.IntegerPac.Autia.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Pacda.viewQuiet_ok :
    Forms.IntegerPac.Pacda.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Autda.viewQuiet_ok :
    Forms.IntegerPac.Autda.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Autdb.viewQuiet_ok :
    Forms.IntegerPac.Autdb.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Pacia.viewQuiet_ok :
    Forms.IntegerPac.Pacia.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Pacdb.viewQuiet_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.IntegerPac.Autib.viewQuiet_ok :
    Forms.IntegerPac.Autib.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
