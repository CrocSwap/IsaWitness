module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorArithmetic.SqrdmlshElementVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Smaxp.viewQuiet_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Shll.viewQuiet_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UrshlVector.viewQuiet_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UqaddVector.viewQuiet_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UshlScalar.viewQuiet_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Uaddlp.viewQuiet_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Addv.viewQuiet_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Usubl.viewQuiet_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Cmhs.viewQuiet_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UabalVector.viewQuiet_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
