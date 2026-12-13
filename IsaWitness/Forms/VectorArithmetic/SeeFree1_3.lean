module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SmullElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmullElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlslScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlslScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrhaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrhaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgtRegScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgtRegScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.MulVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MulVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.ShaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.ShaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.ShlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.ShlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SabaVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SabaVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.MulElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MulElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmaxVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmaxVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmleZero.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmleZero.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrsraVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrsraVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
