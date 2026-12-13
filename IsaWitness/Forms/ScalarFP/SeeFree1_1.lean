module
public import IsaWitness.Forms.ScalarFP.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.FcvtzsFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtzsFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcmpe.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcmpe.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmsFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmsFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FmovImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FmovImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtnuHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtnuHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtzuFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtzuFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
