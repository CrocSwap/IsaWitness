module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasHalfVector.calls_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauFullVector.calls_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcmp.calls_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.Calls Forms.ScalarFP.Fcmp.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuFullVector.calls_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtau.calls_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtau.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.calls_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.Calls Forms.ScalarFP.ToIntScaled.Fcvtzu.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
