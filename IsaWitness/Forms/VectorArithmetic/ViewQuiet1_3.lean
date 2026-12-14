module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorArithmetic.SmullElement.viewQuiet_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UrhaddVector.viewQuiet_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.viewQuiet_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.MulVector.viewQuiet_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.ShaddVector.viewQuiet_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.ShlScalar.viewQuiet_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SabaVector.viewQuiet_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.MulElement.viewQuiet_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UmaxVector.viewQuiet_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.CmleZero.viewQuiet_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UrsraVector.viewQuiet_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
