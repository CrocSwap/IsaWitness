module
public import IsaWitness.Forms.ScalarFP.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.FcvtasFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtasFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtnuFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtnuFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtpsFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpsFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtnuHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtnuHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fadd.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fadd.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtmuFullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtmuFullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.NegatedArithmetic.Fnmul.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fmov.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fmov.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
