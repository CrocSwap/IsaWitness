module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fneg.writes_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.Writes Forms.ScalarFP.Fneg.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.writes) := by
  wk_walk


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


theorem Forms.ScalarFP.FcvtpuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtasFullVector.writes_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtl.writes_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtl.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtxnScalar.writes_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtxnScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtps.writes_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtps.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.writes_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtxnVector.writes_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtxnVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtns.writes_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtns.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.FromIntScaled.Scvtf.writes_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Writes Forms.ScalarFP.FromIntScaled.Scvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtpu.writes_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtpu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvt.writes_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.Writes Forms.ScalarFP.Fcvt.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.writes_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuFullVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
