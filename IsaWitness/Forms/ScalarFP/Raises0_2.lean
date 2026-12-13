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

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.raiseKinds_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Raises Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnuFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzuHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnsFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzsFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzsHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.raiseKinds_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Raises Forms.ScalarFP.ToIntScaled.Fcvtzs.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtzu.raiseKinds_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtzu.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtzs.raiseKinds_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtzs.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fjcvtzs.raiseKinds_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs
      (·.Raises Forms.ScalarFP.Fjcvtzs.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
