module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.framesOk :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
