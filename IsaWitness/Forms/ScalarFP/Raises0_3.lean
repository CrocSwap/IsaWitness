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

theorem Forms.ScalarFP.MinMax.Fminnm.raiseKinds_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.Raises Forms.ScalarFP.MinMax.Fminnm.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpuHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmsHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtn.raiseKinds_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtn.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.raiseKinds_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.Raises Forms.ScalarFP.NegatedArithmetic.Fmsub.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpsHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcsel.raiseKinds_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcsel.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmsFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fneg.raiseKinds_ok :
    Forms.ScalarFP.Fneg.data.AllProgs
      (·.Raises Forms.ScalarFP.Fneg.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
