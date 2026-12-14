module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld2Lane.framesOk :
    Forms.SimdStructure.Ld2Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4.framesOk :
    Forms.SimdStructure.Ld4.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St1.framesOk :
    Forms.SimdStructure.St1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4Lane.framesOk :
    Forms.SimdStructure.Ld4Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St2.framesOk :
    Forms.SimdStructure.St2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St2Lane.framesOk :
    Forms.SimdStructure.St2Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St3LanePost.framesOk :
    Forms.SimdStructure.St3LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St4.framesOk :
    Forms.SimdStructure.St4.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld1.framesOk :
    Forms.SimdStructure.Ld1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld2MultiplePost.framesOk :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4MultiplePost.framesOk :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3Replicate.framesOk :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
