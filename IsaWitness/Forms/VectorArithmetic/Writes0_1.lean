module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UmlslElement.writes_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlslElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uadalp.writes_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uadalp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlsElement.writes_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlsElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SubScalar.writes_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SminVector.writes_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SminVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshrScalar.writes_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Umaxv.writes_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Umaxv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.writes_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqxtnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ummla.writes_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ummla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Clz.writes_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.Writes Forms.VectorArithmetic.Clz.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sadalp.writes_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sadalp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SdotElement.writes_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SdotElement.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
