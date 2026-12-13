module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
-- The kit exposes SafeRaises' body (C1); keep rk_walk from unfolding it (whnf blow-up).
attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

theorem Forms.ScalarFP.Fmadd.raiseKinds_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs
      (·.Raises Forms.ScalarFP.Fmadd.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fccmpe.raiseKinds_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs
      (·.Raises Forms.ScalarFP.Fccmpe.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.raiseKinds_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Ucvtf.raiseKinds_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs
      (·.Raises Forms.ScalarFP.Ucvtf.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.raiseKinds_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Raises Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.MinMax.Fmax.raiseKinds_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs
      (·.Raises Forms.ScalarFP.MinMax.Fmax.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.raiseKinds_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Raises Forms.ScalarFP.FcvtauHalfVector.data.raiseKinds) := by
  rk_walk

theorem Forms.ScalarFP.Fsub.raiseKinds_ok :
    Forms.ScalarFP.Fsub.data.AllProgs
      (·.Raises Forms.ScalarFP.Fsub.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
