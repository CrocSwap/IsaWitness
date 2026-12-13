module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtpuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasFullVector.framesOk :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtl.framesOk :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.framesOk :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtxnScalar.framesOk :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtps.framesOk :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.framesOk :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtxnVector.framesOk :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtns.framesOk :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
