module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fabs.framesOk :
    Forms.ScalarFP.Fabs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.framesOk :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsFullVector.framesOk :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fdiv.framesOk :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuFullVector.framesOk :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauFullScalar.framesOk :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.framesOk :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
