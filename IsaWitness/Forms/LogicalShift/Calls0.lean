module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalShift.Orn.calls_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.Calls Forms.LogicalShift.Orn.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Eon.calls_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.Calls Forms.LogicalShift.Eon.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Ands.calls_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.Calls Forms.LogicalShift.Ands.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Bics.calls_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.Calls Forms.LogicalShift.Bics.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Bic.calls_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.Calls Forms.LogicalShift.Bic.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.And.calls_ok :
    Forms.LogicalShift.And.data.AllProgs (·.Calls Forms.LogicalShift.And.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Eor.calls_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.Calls Forms.LogicalShift.Eor.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Orr.calls_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.Calls Forms.LogicalShift.Orr.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
