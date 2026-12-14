module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).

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

theorem Forms.ScalarFP.FromIntScaled.Scvtf.raiseKinds_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.FromIntScaled.Scvtf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtpu.raiseKinds_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtpu.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvt.raiseKinds_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvt.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzuFullVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
