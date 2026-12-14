module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmhsScalar.calls_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmhsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.calls_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AbsVector.calls_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AbsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshrnScalar.calls_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cnt.calls_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.Calls Forms.VectorArithmetic.Cnt.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.calls_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshrScalar.calls_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlslElement.calls_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlslElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sshll.calls_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sshll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlalElement.calls_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlalElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtZeroScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
