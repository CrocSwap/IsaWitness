module
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table2` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.Urecpe.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Urecpe.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshrnVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshrnVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshluImmediateVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshluImmediateVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SdotVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SdotVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmeqZero.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmeqZero.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqnegScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqnegScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqsubVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqsubVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SsraVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SsraVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgtZero.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgtZero.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmullElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmullElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
