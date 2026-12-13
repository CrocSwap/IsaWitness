module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtasFullScalar.calls_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuFullVector.calls_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fadd.calls_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.Calls Forms.ScalarFP.Fadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmul.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fmov.calls_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.Calls Forms.ScalarFP.Fmov.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
