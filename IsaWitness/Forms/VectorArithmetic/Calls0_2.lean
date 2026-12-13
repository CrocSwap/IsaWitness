module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SliVector.calls_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SliVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Subhn.calls_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Subhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabdVector.calls_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabdVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UminVector.calls_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UminVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Shrn.calls_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs (·.Calls Forms.VectorArithmetic.Shrn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmaxVector.calls_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmaxVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqabsVector.calls_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqabsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlalElement.calls_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlalElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabdlVector.calls_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabdlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhVector.calls_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
