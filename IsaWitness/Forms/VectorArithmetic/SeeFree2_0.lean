module
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table2` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SqsubVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqsubVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqxtunScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqxtunScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrsraScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrsraScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmeqRegScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmeqRegScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmullIndexedVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmullIndexedVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgeReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgeReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SsraScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SsraScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlslIndexedVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Sminp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Sminp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.NegVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.NegVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlalScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlalScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrshrnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrshrnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
