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

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpuFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.raiseKinds_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.FromIntScaled.Ucvtf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.MinMax.Fmin.raiseKinds_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs
      (·.Raises Forms.ScalarFP.MinMax.Fmin.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtnu.raiseKinds_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtnu.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FmovGen.raiseKinds_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs
      (·.Raises Forms.ScalarFP.FmovGen.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzuHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
