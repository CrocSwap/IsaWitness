module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.VectorArithmetic.UmlslElement.viewQuiet_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Uadalp.viewQuiet_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.MlsElement.viewQuiet_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SubScalar.viewQuiet_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SminVector.viewQuiet_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UshrScalar.viewQuiet_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Umaxv.viewQuiet_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.UqxtnScalar.viewQuiet_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Ummla.viewQuiet_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Clz.viewQuiet_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.Sadalp.viewQuiet_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorArithmetic.SdotElement.viewQuiet_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
