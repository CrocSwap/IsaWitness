module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.framesOk :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.framesOk :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.framesOk :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.framesOk :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.framesOk :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtzu.framesOk :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtzs.framesOk :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fjcvtzs.framesOk :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
