module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for ScalarFP chunk 1 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.ScalarFP.FcvtmuHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.callArgs_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fmul.callArgs_ok :
    Forms.ScalarFP.Fmul.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Scvtf.callArgs_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpuHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.callArgs_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtasFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtl.callArgs_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtxnScalar.callArgs_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtps.callArgs_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtxnVector.callArgs_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtns.callArgs_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FromIntScaled.Scvtf.callArgs_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvtpu.callArgs_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcvt.callArgs_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzuFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fmadd.callArgs_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fccmpe.callArgs_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.callArgs_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Ucvtf.callArgs_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.MinMax.Fmax.callArgs_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtauHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fsub.callArgs_ok :
    Forms.ScalarFP.Fsub.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzsFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fcmpe.callArgs_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmsFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FmovImm.callArgs_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.callArgs_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.callArgs_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtasFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnuFullVector.callArgs_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.callArgs_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.callArgs_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fadd.callArgs_ok :
    Forms.ScalarFP.Fadd.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.callArgs_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.callArgs_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.callArgs_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.Fmov.callArgs_ok :
    Forms.ScalarFP.Fmov.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.callArgs_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
