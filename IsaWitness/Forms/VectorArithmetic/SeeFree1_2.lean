module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SuqaddScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SuqaddScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.MlsVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MlsVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqxtnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqxtnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Sminv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Sminv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UdotElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UdotElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmeqZeroScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmeqZeroScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Saddlv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Saddlv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmulhVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmulhVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Rev32.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Rev32.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrshrVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrshrVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
