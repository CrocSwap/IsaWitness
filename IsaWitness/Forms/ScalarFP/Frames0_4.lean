module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsHalfVector.framesOk :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.framesOk :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.framesOk :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtasHalfVector.framesOk :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.framesOk :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtauFullVector.framesOk :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcmp.framesOk :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuFullVector.framesOk :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtau.framesOk :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.framesOk :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.framesOk :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
