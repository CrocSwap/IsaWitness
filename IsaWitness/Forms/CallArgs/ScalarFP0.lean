module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for ScalarFP chunk 0 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.callArgs_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.callArgs_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.MinMax.Fmin.callArgs_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtnu.callArgs_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.callArgs_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FmovGen.callArgs_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.callArgs_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fabs.callArgs_ok :
    Forms.ScalarFP.Fabs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpsFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fdiv.callArgs_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpuFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtauFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.callArgs_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnsFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.callArgs_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.callArgs_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtzu.callArgs_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtzs.callArgs_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fjcvtzs.callArgs_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.MinMax.Fminnm.callArgs_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtn.callArgs_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.callArgs_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcsel.callArgs_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fneg.callArgs_ok :
    Forms.ScalarFP.Fneg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzsHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.callArgs_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtasHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.callArgs_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtauFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcmp.callArgs_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmuFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtau.callArgs_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.callArgs_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtms.callArgs_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtas.callArgs_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fccmp.callArgs_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtmu.callArgs_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
