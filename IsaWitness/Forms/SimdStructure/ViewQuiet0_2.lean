module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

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

end
end IsaWitness.Forms.Impl
