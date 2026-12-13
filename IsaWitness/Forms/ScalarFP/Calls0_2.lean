module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsFullVector.calls_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.calls_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Calls Forms.ScalarFP.ToIntScaled.Fcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtzu.calls_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtzu.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtzs.calls_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fjcvtzs.calls_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Calls Forms.ScalarFP.Fjcvtzs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
