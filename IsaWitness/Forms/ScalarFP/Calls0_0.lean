module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.calls_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Calls Forms.ScalarFP.FromIntScaled.Ucvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmin.calls_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.Calls Forms.ScalarFP.MinMax.Fmin.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtnu.calls_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtnu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FmovGen.calls_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.Calls Forms.ScalarFP.FmovGen.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
