module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).
attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

theorem Forms.ScalarFP.FcvtpuHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpuHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtasFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtasFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpsHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtl.raiseKinds_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtl.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtasHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtxnScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtxnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtps.raiseKinds_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtps.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnsHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtxnVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtxnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtns.raiseKinds_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtns.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
