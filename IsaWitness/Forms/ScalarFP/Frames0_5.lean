module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fcvtms.framesOk :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtas.framesOk :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fccmp.framesOk :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fcvtmu.framesOk :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.framesOk :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.framesOk :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.framesOk :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.framesOk :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Fmul.framesOk :
    Forms.ScalarFP.Fmul.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.ScalarFP.Scvtf.framesOk :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
