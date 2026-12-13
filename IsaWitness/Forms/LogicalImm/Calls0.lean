module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalImm.Eor.calls_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.Calls Forms.LogicalImm.Eor.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.And.calls_ok :
    Forms.LogicalImm.And.data.AllProgs (·.Calls Forms.LogicalImm.And.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.Orr.calls_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.Calls Forms.LogicalImm.Orr.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.Ands.calls_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.Calls Forms.LogicalImm.Ands.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
