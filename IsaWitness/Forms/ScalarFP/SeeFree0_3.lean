module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.MinMax.Fminnm.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.MinMax.Fminnm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtpuHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpuHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmsHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmsHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtn.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.NegatedArithmetic.Fmsub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtpsHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpsHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcsel.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcsel.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmsFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmsFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fneg.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fneg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
