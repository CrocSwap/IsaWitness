module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalImm.Eor.writes_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.Writes Forms.LogicalImm.Eor.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.And.writes_ok :
    Forms.LogicalImm.And.data.AllProgs (·.Writes Forms.LogicalImm.And.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.Orr.writes_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.Writes Forms.LogicalImm.Orr.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.Ands.writes_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.Writes Forms.LogicalImm.Ands.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
