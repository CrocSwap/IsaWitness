module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqaddVector.writes_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrsraVector.writes_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.writes_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlVector.writes_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqaddScalar.writes_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqnegVector.writes_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqnegVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.writes_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cls.writes_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.Writes Forms.VectorArithmetic.Cls.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddl.writes_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshrScalar.writes_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrhaddVector.writes_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smaxv.writes_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smaxv.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
