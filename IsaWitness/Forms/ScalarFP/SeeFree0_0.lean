module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtpuFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpuFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FromIntScaled.Ucvtf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.MinMax.Fmin.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.MinMax.Fmin.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtnu.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtnu.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FmovGen.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FmovGen.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtzuHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtzuHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
