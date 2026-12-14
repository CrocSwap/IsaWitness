module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.viewQuiet_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.viewQuiet_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.MinMax.Fmin.viewQuiet_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.Fcvtnu.viewQuiet_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.viewQuiet_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FmovGen.viewQuiet_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.viewQuiet_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.viewQuiet_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
