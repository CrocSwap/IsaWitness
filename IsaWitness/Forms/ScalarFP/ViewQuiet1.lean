module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! Coalesced ViewQuiet facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.ScalarFP.Fmadd.viewQuiet_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fccmpe.viewQuiet_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Ucvtf.viewQuiet_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.MinMax.Fmax.viewQuiet_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtauHalfVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fsub.viewQuiet_ok :
    Forms.ScalarFP.Fsub.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtzsFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fcmpe.viewQuiet_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtmsFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FmovImm.viewQuiet_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtasFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnuFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fadd.viewQuiet_ok :
    Forms.ScalarFP.Fadd.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.viewQuiet_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fmov.viewQuiet_ok :
    Forms.ScalarFP.Fmov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
