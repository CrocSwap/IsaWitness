module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.UmlslElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmlslElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uadalp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uadalp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.MlsElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MlsElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SubScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SubScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SminVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SminVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UshrScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UshrScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Umaxv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Umaxv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqxtnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqxtnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ummla.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ummla.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Clz.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Clz.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Sadalp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Sadalp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SdotElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SdotElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
