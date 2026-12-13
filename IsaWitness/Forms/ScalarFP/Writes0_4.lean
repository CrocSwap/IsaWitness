module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsHalfVector.writes_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtasHalfVector.writes_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauFullVector.writes_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcmp.writes_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.Writes Forms.ScalarFP.Fcmp.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmuFullVector.writes_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmuFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtau.writes_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtau.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.writes_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.Writes Forms.ScalarFP.ToIntScaled.Fcvtzu.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
