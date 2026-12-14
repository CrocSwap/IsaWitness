module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fmadd.writes_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.Writes Forms.ScalarFP.Fmadd.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fccmpe.writes_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.Writes Forms.ScalarFP.Fccmpe.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Ucvtf.writes_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.Writes Forms.ScalarFP.Ucvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.MinMax.Fmax.writes_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.Writes Forms.ScalarFP.MinMax.Fmax.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.writes_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fsub.writes_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.Writes Forms.ScalarFP.Fsub.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
