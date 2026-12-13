module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld2Lane.calls_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld2Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4.calls_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.Calls Forms.SimdStructure.Ld4.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St1.calls_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.Calls Forms.SimdStructure.St1.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4Lane.calls_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld4Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2.calls_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.Calls Forms.SimdStructure.St2.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2Lane.calls_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs (·.Calls Forms.SimdStructure.St2Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St3LanePost.calls_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St3LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St4.calls_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.Calls Forms.SimdStructure.St4.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1.calls_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.Calls Forms.SimdStructure.Ld1.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2MultiplePost.calls_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld2MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4MultiplePost.calls_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld4MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3Replicate.calls_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3Replicate.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
