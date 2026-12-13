module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld1LanePost.calls_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3.calls_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.Calls Forms.SimdStructure.Ld3.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1MultiplePost.calls_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3LanePost.calls_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3LanePost.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
