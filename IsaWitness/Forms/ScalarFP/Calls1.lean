module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.Fmadd.calls_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.Calls Forms.ScalarFP.Fmadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fccmpe.calls_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.Calls Forms.ScalarFP.Fccmpe.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Ucvtf.calls_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.Calls Forms.ScalarFP.Ucvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmax.calls_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.Calls Forms.ScalarFP.MinMax.Fmax.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauHalfVector.calls_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fsub.calls_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.Calls Forms.ScalarFP.Fsub.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsFullVector.calls_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcmpe.calls_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.Calls Forms.ScalarFP.Fcmpe.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsFullVector.calls_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FmovImm.calls_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.Calls Forms.ScalarFP.FmovImm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasFullScalar.calls_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuFullVector.calls_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fadd.calls_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.Calls Forms.ScalarFP.Fadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmul.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fmov.calls_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.Calls Forms.ScalarFP.Fmov.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
