module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.ScalarFP.Fmadd.drawsSafe_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fccmpe.drawsSafe_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Ucvtf.drawsSafe_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmax.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fsub.drawsSafe_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcmpe.drawsSafe_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FmovImm.drawsSafe_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fadd.drawsSafe_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fmov.drawsSafe_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
