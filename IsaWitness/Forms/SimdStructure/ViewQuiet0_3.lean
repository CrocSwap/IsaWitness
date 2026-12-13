module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table

/-! View-quiet facts (`viewQuiet_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_viewquiet.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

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
