module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld1LanePost.framesOk :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3.framesOk :
    Forms.SimdStructure.Ld3.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld1MultiplePost.framesOk :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3LanePost.framesOk :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
