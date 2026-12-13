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

theorem Forms.ScalarFP.Fabs.raiseKinds_ok :
    Forms.ScalarFP.Fabs.data.AllProgs
      (·.Raises Forms.ScalarFP.Fabs.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmsHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpsFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpsFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fdiv.raiseKinds_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs
      (·.Raises Forms.ScalarFP.Fdiv.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpuFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpuFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnsFullScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
