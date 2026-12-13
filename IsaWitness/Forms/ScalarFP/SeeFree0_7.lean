module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.FromIntScaled.Scvtf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FromIntScaled.Scvtf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtpu.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtpu.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvt.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvt.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtauHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtauHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtzuFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtzuFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
