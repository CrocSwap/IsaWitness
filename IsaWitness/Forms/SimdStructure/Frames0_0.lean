module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St4LanePost.framesOk :
    Forms.SimdStructure.St4LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St1Lane.framesOk :
    Forms.SimdStructure.St1Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St2MultiplePost.framesOk :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St1MultiplePost.framesOk :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St3.framesOk :
    Forms.SimdStructure.St3.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.framesOk :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.framesOk :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld2LanePost.framesOk :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3Lane.framesOk :
    Forms.SimdStructure.Ld3Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld3MultiplePost.framesOk :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.Ld2.framesOk :
    Forms.SimdStructure.Ld2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdStructure.St3Lane.framesOk :
    Forms.SimdStructure.St3Lane.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
