module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.drawsSafe_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmin.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtnu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FmovGen.drawsSafe_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fabs.drawsSafe_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fdiv.drawsSafe_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.drawsSafe_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtzu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtzs.drawsSafe_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fjcvtzs.drawsSafe_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fminnm.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtn.drawsSafe_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcsel.drawsSafe_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fneg.drawsSafe_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcmp.drawsSafe_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtau.drawsSafe_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.drawsSafe_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtms.drawsSafe_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtas.drawsSafe_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fccmp.drawsSafe_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtmu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fmul.drawsSafe_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Scvtf.drawsSafe_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtl.drawsSafe_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtxnScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtps.drawsSafe_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtxnVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtns.drawsSafe_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FromIntScaled.Scvtf.drawsSafe_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtpu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvt.drawsSafe_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
