module
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table2` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SqdmullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlshScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlshScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqsubScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqsubScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshrunVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshrunVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlalIndexedVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmleZeroScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmleZeroScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SriVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SriVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrsraScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrsraScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uaddlv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uaddlv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
