module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqaddVector.calls_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrsraVector.calls_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullScalar.calls_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlVector.calls_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqaddScalar.calls_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqnegVector.calls_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqnegVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalVector.calls_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cls.calls_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.Calls Forms.VectorArithmetic.Cls.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddl.calls_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshrScalar.calls_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrhaddVector.calls_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smaxv.calls_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smaxv.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
