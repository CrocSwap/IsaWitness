module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.framesOk :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.framesOk :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmin.framesOk :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtnu.framesOk :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FmovGen.framesOk :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fabs.framesOk :
    Forms.ScalarFP.Fabs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.framesOk :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsFullVector.framesOk :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fdiv.framesOk :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuFullVector.framesOk :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauFullScalar.framesOk :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.framesOk :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.framesOk :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.framesOk :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.framesOk :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.framesOk :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.framesOk :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtzu.framesOk :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtzs.framesOk :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fjcvtzs.framesOk :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fminnm.framesOk :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.framesOk :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtn.framesOk :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.framesOk :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcsel.framesOk :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.framesOk :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fneg.framesOk :
    Forms.ScalarFP.Fneg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsHalfVector.framesOk :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.framesOk :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasHalfVector.framesOk :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauFullVector.framesOk :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcmp.framesOk :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuFullVector.framesOk :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtau.framesOk :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.framesOk :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtms.framesOk :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtas.framesOk :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fccmp.framesOk :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtmu.framesOk :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.framesOk :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fmul.framesOk :
    Forms.ScalarFP.Fmul.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Scvtf.framesOk :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasFullVector.framesOk :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtl.framesOk :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.framesOk :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtxnScalar.framesOk :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtps.framesOk :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.framesOk :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtxnVector.framesOk :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtns.framesOk :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FromIntScaled.Scvtf.framesOk :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtpu.framesOk :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvt.framesOk :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.framesOk :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.framesOk :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
