module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fmadd.framesOk :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.framesOk :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fccmpe.framesOk :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Ucvtf.framesOk :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmax.framesOk :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.framesOk :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fsub.framesOk :
    Forms.ScalarFP.Fsub.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
