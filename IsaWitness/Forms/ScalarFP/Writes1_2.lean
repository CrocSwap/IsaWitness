module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtasFullScalar.writes_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.writes_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fadd.writes_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.Writes Forms.ScalarFP.Fadd.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fnmul.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fmov.writes_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.Writes Forms.ScalarFP.Fmov.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
