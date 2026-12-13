module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.writes_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.writes_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Writes Forms.ScalarFP.ToIntScaled.Fcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtzu.writes_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtzu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtzs.writes_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fjcvtzs.writes_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Writes Forms.ScalarFP.Fjcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
