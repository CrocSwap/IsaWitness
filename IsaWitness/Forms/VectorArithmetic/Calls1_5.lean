module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UdotVector.calls_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.PmulVector.calls_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.PmulVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlVector.calls_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmhi.calls_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.Calls Forms.VectorArithmetic.Cmhi.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtunVector.calls_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddVector.calls_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabdlVector.calls_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabdlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlslVector.calls_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhElementScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
