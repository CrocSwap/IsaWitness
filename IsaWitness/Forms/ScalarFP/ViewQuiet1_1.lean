module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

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

end
end IsaWitness.Forms.Impl
