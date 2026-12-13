module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fmadd.calls_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.Calls Forms.ScalarFP.Fmadd.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fccmpe.calls_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.Calls Forms.ScalarFP.Fccmpe.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.calls_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Ucvtf.calls_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.Calls Forms.ScalarFP.Ucvtf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.MinMax.Fmax.calls_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.Calls Forms.ScalarFP.MinMax.Fmax.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauHalfVector.calls_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fsub.calls_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.Calls Forms.ScalarFP.Fsub.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
