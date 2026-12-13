module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorArithmetic.UsdotElement.viewQuiet_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqshrnVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Ushl.viewQuiet_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UqshlScalar.viewQuiet_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SshrVector.viewQuiet_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UabdVector.viewQuiet_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqrshrnVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Saddl.viewQuiet_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Ssubw.viewQuiet_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
