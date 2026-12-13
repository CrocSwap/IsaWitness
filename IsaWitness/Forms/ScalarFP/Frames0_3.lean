module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.MinMax.Fminnm.framesOk :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.framesOk :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtn.framesOk :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.framesOk :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcsel.framesOk :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.framesOk :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fneg.framesOk :
    Forms.ScalarFP.Fneg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
