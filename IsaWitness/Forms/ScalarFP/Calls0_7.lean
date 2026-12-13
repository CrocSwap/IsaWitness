module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FromIntScaled.Scvtf.calls_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Calls Forms.ScalarFP.FromIntScaled.Scvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtpu.calls_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtpu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvt.calls_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.Calls Forms.ScalarFP.Fcvt.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuFullVector.calls_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuFullVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
