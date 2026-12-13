module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.FcvtzsHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtzsHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmuHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmuHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtasHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtasHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtauFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtauFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcmp.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcmp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmuFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmuFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtau.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtau.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtnsHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtnsHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ToIntScaled.Fcvtzu.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
