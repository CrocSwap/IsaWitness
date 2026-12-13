module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St2LanePost.framesOk :
    Forms.SimdStructure.St2LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.framesOk :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld1Replicate.framesOk :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld1Lane.framesOk :
    Forms.SimdStructure.Ld1Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld2Replicate.framesOk :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4LanePost.framesOk :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.framesOk :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4Replicate.framesOk :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St4Lane.framesOk :
    Forms.SimdStructure.St4Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St3MultiplePost.framesOk :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St1LanePost.framesOk :
    Forms.SimdStructure.St1LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St4MultiplePost.framesOk :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
