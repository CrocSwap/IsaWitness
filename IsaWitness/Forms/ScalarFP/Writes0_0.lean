module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.writes_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Writes Forms.ScalarFP.FromIntScaled.Ucvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.MinMax.Fmin.writes_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.Writes Forms.ScalarFP.MinMax.Fmin.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtnu.writes_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtnu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FmovGen.writes_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.Writes Forms.ScalarFP.FmovGen.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
