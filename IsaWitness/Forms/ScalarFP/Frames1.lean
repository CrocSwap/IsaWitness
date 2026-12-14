module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.Fmadd.framesOk :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fccmpe.framesOk :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Ucvtf.framesOk :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmax.framesOk :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.framesOk :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fsub.framesOk :
    Forms.ScalarFP.Fsub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsFullVector.framesOk :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcmpe.framesOk :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsFullVector.framesOk :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FmovImm.framesOk :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.framesOk :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.framesOk :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasFullScalar.framesOk :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.framesOk :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.framesOk :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fadd.framesOk :
    Forms.ScalarFP.Fadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.framesOk :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fmov.framesOk :
    Forms.ScalarFP.Fmov.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
