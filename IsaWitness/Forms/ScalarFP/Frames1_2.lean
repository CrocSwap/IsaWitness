module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtasFullScalar.framesOk :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.framesOk :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.framesOk :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.framesOk :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fadd.framesOk :
    Forms.ScalarFP.Fadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.framesOk :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.framesOk :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fmov.framesOk :
    Forms.ScalarFP.Fmov.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
