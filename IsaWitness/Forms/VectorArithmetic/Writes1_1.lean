module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqshlImmediateVector.writes_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ursqrte.writes_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ursqrte.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShsubVector.writes_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.writes_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SuqaddVector.writes_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SuqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Xtn.writes_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.Writes Forms.VectorArithmetic.Xtn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.writes_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddw.writes_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usmmla.writes_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usmmla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UhaddVector.writes_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshrVector.writes_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.NegScalar.writes_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.NegScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
