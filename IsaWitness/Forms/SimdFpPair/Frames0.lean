module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpPair.StpPost.framesOk :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpPost.framesOk :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpOffset.framesOk :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.StpPre.framesOk :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpPre.framesOk :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.Stnp.framesOk :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.StpOffset.framesOk :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.Ldnp.framesOk :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
