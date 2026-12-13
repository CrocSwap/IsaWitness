module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.ScalarFP.Fabs.viewQuiet_ok :
    Forms.ScalarFP.Fabs.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtpsFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fdiv.viewQuiet_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtpuFullVector.viewQuiet_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtauFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.viewQuiet_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
