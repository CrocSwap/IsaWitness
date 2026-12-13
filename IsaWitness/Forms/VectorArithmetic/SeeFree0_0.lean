module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.UsdotElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsdotElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshrnVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshrnVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ushl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ushl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlahElementVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlahElementVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SshrVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SshrVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UabdVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UabdVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmulhElementVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmulhElementVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshluImmediateScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshluImmediateScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Saddl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Saddl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ssubw.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ssubw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
