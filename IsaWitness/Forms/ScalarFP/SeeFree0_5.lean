module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.Fcvtms.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtms.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtas.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtas.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fccmp.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fccmp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtmu.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtmu.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmuHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmuHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.MinMax.Fmaxnm.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.MinMax.Fmaxnm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fmul.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fmul.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Scvtf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Scvtf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
