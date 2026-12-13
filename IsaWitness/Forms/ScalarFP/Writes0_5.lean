module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fcvtms.writes_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtms.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtas.writes_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtas.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fccmp.writes_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.Writes Forms.ScalarFP.Fccmp.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtmu.writes_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtmu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.writes_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.Writes Forms.ScalarFP.MinMax.Fmaxnm.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fmul.writes_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.Writes Forms.ScalarFP.Fmul.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Scvtf.writes_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.Writes Forms.ScalarFP.Scvtf.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
