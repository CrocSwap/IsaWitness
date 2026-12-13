module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.AddpVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AddpVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UabaVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UabaVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UsqaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsqaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqxtnVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqxtnVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SmlslVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmlslVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Rsubhn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Rsubhn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Rbit.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Rbit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqsubScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqsubScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqrshrnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqrshrnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Addhn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Addhn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.MlaElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MlaElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
