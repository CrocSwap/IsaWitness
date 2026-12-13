module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FromIntScaled.Scvtf.framesOk :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtpu.framesOk :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvt.framesOk :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.framesOk :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.framesOk :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
