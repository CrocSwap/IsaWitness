module
public import IsaWitness.Forms.ScalarFP.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.FcvtpuHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpuHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtasFullVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtasFullVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtpsHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtpsHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtl.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtasHalfScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtasHalfScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtxnScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtxnScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtps.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtps.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtnsHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtnsHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtxnVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtxnVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fcvtns.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fcvtns.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
