module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.Fmadd.writes_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.Writes Forms.ScalarFP.Fmadd.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fccmpe.writes_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.Writes Forms.ScalarFP.Fccmpe.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Ucvtf.writes_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.Writes Forms.ScalarFP.Ucvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.MinMax.Fmax.writes_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.Writes Forms.ScalarFP.MinMax.Fmax.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.writes_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fsub.writes_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.Writes Forms.ScalarFP.Fsub.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.FcvtzsFullVector.writes_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcmpe.writes_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.Writes Forms.ScalarFP.Fcmpe.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmsFullVector.writes_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FmovImm.writes_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.Writes Forms.ScalarFP.FmovImm.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuFullScalar.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.FcvtasFullScalar.writes_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.writes_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fadd.writes_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.Writes Forms.ScalarFP.Fadd.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fnmul.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fmov.writes_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.Writes Forms.ScalarFP.Fmov.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
