module
public import IsaWitness.Forms.ScalarFP.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.Fmadd.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fmadd.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fccmpe.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fccmpe.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Ucvtf.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Ucvtf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.MinMax.Fmax.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.MinMax.Fmax.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.FcvtauHalfVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.FcvtauHalfVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.ScalarFP.Fsub.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.Fsub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
