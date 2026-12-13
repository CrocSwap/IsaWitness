module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FromIntScaled.Scvtf.writes_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Writes Forms.ScalarFP.FromIntScaled.Scvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtpu.writes_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtpu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvt.writes_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.Writes Forms.ScalarFP.Fcvt.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.writes_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuFullVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
