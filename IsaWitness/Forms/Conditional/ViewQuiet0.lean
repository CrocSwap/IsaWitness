module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.Conditional.CcmpReg.viewQuiet_ok :
    Forms.Conditional.CcmpReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.CcmnImm.viewQuiet_ok :
    Forms.Conditional.CcmnImm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.Csinv.viewQuiet_ok :
    Forms.Conditional.Csinv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.Csneg.viewQuiet_ok :
    Forms.Conditional.Csneg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.Csinc.viewQuiet_ok :
    Forms.Conditional.Csinc.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.Csel.viewQuiet_ok :
    Forms.Conditional.Csel.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.CcmpImm.viewQuiet_ok :
    Forms.Conditional.CcmpImm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Conditional.CcmnReg.viewQuiet_ok :
    Forms.Conditional.CcmnReg.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
