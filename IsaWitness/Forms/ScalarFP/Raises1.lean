module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).
attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

theorem Forms.ScalarFP.Fmadd.raiseKinds_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs
      (·.Raises Forms.ScalarFP.Fmadd.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fccmpe.raiseKinds_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs
      (·.Raises Forms.ScalarFP.Fccmpe.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Ucvtf.raiseKinds_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.Ucvtf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.MinMax.Fmax.raiseKinds_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs
      (·.Raises Forms.ScalarFP.MinMax.Fmax.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fsub.raiseKinds_ok :
    Forms.ScalarFP.Fsub.data.AllProgs
      (·.Raises Forms.ScalarFP.Fsub.data.raiseKinds) := by
  rk_walk

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
