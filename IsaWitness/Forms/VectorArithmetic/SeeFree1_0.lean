module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SmlalVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmlalVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqaddScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqaddScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SmullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqabsScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqabsScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshrnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshrnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshrunScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshrunScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqrshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqrshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.AddpScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AddpScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Usubw.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Usubw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UhsubVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UhsubVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SudotElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SudotElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlshElementScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
