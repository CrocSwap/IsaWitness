module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SuqaddScalar.writes_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SuqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlsVector.writes_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.writes_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sminv.writes_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sminv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UdotElement.writes_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UdotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshlVector.writes_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.writes_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddlv.writes_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddlv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.writes_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev32.writes_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev32.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshrVector.writes_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshrVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
