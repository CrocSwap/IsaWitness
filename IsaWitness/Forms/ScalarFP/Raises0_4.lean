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

theorem Forms.ScalarFP.FcvtzsHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzsHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmuHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtasHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtasHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.raiseKinds_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.Raises Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcmp.raiseKinds_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcmp.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmuFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmuFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtau.raiseKinds_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtau.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnsHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.raiseKinds_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.Raises Forms.ScalarFP.ToIntScaled.Fcvtzu.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
