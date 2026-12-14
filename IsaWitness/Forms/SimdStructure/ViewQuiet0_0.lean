module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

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

end
end IsaWitness.Forms.Impl
