module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.framesOk :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.framesOk :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmin.framesOk :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtnu.framesOk :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FmovGen.framesOk :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
