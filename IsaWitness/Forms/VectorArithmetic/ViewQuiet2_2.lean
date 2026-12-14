module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorArithmetic.SqdmullVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqsubScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqshrunVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.viewQuiet_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.viewQuiet_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SriVector.viewQuiet_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UmullVector.viewQuiet_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SshlScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SrsraScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UqrshrnVector.viewQuiet_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Uaddlv.viewQuiet_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
