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

theorem Forms.ScalarFP.FcvtzsFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzsFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcmpe.raiseKinds_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcmpe.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtmsFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtmsFullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FmovImm.raiseKinds_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs
      (·.Raises Forms.ScalarFP.FmovImm.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtnuHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.raiseKinds_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzuFullScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
