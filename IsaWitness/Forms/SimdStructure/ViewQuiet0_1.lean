module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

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

end
end IsaWitness.Forms.Impl
