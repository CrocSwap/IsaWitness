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

theorem Forms.ScalarFP.Fcvtms.raiseKinds_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtms.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtas.raiseKinds_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtas.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fccmp.raiseKinds_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs
      (·.Raises Forms.ScalarFP.Fccmp.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtmu.raiseKinds_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtmu.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmuHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.raiseKinds_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.Raises Forms.ScalarFP.MinMax.Fmaxnm.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fmul.raiseKinds_ok :
    Forms.ScalarFP.Fmul.data.AllProgs
      (·.Raises Forms.ScalarFP.Fmul.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Scvtf.raiseKinds_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.Scvtf.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
