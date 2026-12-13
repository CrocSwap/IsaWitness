module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.CmeqReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmeqReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlslIndexedScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmtstScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmtstScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.ShlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.ShlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmulhElementScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmulhElementScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.AddScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AddScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Saddw.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Saddw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UsqaddScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsqaddScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
