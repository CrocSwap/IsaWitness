module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FromIntScaled.Scvtf.raiseKinds_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.FromIntScaled.Scvtf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvtpu.raiseKinds_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvtpu.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fcvt.raiseKinds_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs
      (·.Raises Forms.ScalarFP.Fcvt.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.raiseKinds_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauHalfScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtzuFullVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
