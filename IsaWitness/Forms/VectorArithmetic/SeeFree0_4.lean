module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.CmhsScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmhsScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshlImmediateScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshlImmediateScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlahScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlahScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.AbsVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AbsVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshrnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshrnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Cnt.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Cnt.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmulhScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmulhScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SshrScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SshrScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SmlslElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmlslElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Sshll.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Sshll.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmlalElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmlalElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgtZeroScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgtZeroScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
