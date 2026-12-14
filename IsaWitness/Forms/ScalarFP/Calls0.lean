module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.calls_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Calls Forms.ScalarFP.FromIntScaled.Ucvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmin.calls_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.Calls Forms.ScalarFP.MinMax.Fmin.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtnu.calls_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtnu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FmovGen.calls_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.Calls Forms.ScalarFP.FmovGen.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fabs.calls_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.Calls Forms.ScalarFP.Fabs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsFullVector.calls_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fdiv.calls_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.Calls Forms.ScalarFP.Fdiv.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuFullVector.calls_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauFullScalar.calls_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsFullVector.calls_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.calls_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Calls Forms.ScalarFP.ToIntScaled.Fcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtzu.calls_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtzu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtzs.calls_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fjcvtzs.calls_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Calls Forms.ScalarFP.Fjcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fminnm.calls_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.Calls Forms.ScalarFP.MinMax.Fminnm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtn.calls_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtn.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fmsub.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcsel.calls_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.Calls Forms.ScalarFP.Fcsel.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fneg.calls_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.Calls Forms.ScalarFP.Fneg.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasHalfVector.calls_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauFullVector.calls_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcmp.calls_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.Calls Forms.ScalarFP.Fcmp.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuFullVector.calls_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtau.calls_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtau.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.calls_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.Calls Forms.ScalarFP.ToIntScaled.Fcvtzu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtms.calls_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtms.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtas.calls_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtas.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fccmp.calls_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.Calls Forms.ScalarFP.Fccmp.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtmu.calls_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtmu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.calls_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.Calls Forms.ScalarFP.MinMax.Fmaxnm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fmul.calls_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.Calls Forms.ScalarFP.Fmul.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Scvtf.calls_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.Calls Forms.ScalarFP.Scvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasFullVector.calls_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtl.calls_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtl.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtxnScalar.calls_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.Calls Forms.ScalarFP.FcvtxnScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtps.calls_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtps.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtxnVector.calls_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.Calls Forms.ScalarFP.FcvtxnVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtns.calls_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtns.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FromIntScaled.Scvtf.calls_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Calls Forms.ScalarFP.FromIntScaled.Scvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtpu.calls_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtpu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvt.calls_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.Calls Forms.ScalarFP.Fcvt.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuFullVector.calls_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuFullVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
