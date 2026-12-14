module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UdotVector.writes_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.PmulVector.writes_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.PmulVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlVector.writes_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmhi.writes_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmhi.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtunVector.writes_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddVector.writes_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabdlVector.writes_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabdlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlslVector.writes_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhElementScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
