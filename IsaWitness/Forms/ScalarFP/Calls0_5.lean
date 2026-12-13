module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fcvtms.calls_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtms.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtas.calls_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtas.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fccmp.calls_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.Calls Forms.ScalarFP.Fccmp.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtmu.calls_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtmu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.calls_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.Calls Forms.ScalarFP.MinMax.Fmaxnm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fmul.calls_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.Calls Forms.ScalarFP.Fmul.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.calls_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Scvtf.calls_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.Calls Forms.ScalarFP.Scvtf.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
