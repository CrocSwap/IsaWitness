module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).
attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

theorem Forms.ScalarFP.FcvtasFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtasFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnuFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtpsFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnuHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fadd.raiseKinds_ok :
    Forms.ScalarFP.Fadd.data.AllProgs
      (·.Raises Forms.ScalarFP.Fadd.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmuFullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.raiseKinds_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Raises Forms.ScalarFP.NegatedArithmetic.Fnmul.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fmov.raiseKinds_ok :
    Forms.ScalarFP.Fmov.data.AllProgs
      (·.Raises Forms.ScalarFP.Fmov.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
