module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! Coalesced ViewQuiet facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.SimdStructure.St4LanePost.viewQuiet_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St1Lane.viewQuiet_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St2MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St1MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St3.viewQuiet_ok :
    Forms.SimdStructure.St3.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.viewQuiet_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.viewQuiet_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2LanePost.viewQuiet_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3Lane.viewQuiet_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2.viewQuiet_ok :
    Forms.SimdStructure.Ld2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St3Lane.viewQuiet_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St2LanePost.viewQuiet_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.viewQuiet_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1Replicate.viewQuiet_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1Lane.viewQuiet_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2Replicate.viewQuiet_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4LanePost.viewQuiet_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.viewQuiet_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4Replicate.viewQuiet_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St4Lane.viewQuiet_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St3MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St1LanePost.viewQuiet_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St4MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2Lane.viewQuiet_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4.viewQuiet_ok :
    Forms.SimdStructure.Ld4.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St1.viewQuiet_ok :
    Forms.SimdStructure.St1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4Lane.viewQuiet_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St2.viewQuiet_ok :
    Forms.SimdStructure.St2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St2Lane.viewQuiet_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St3LanePost.viewQuiet_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.St4.viewQuiet_ok :
    Forms.SimdStructure.St4.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1.viewQuiet_ok :
    Forms.SimdStructure.Ld1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld2MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld4MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3Replicate.viewQuiet_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1LanePost.viewQuiet_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3.viewQuiet_ok :
    Forms.SimdStructure.Ld3.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld1MultiplePost.viewQuiet_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdStructure.Ld3LanePost.viewQuiet_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
