module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalShift.Orn.writes_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.Writes Forms.LogicalShift.Orn.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Eon.writes_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.Writes Forms.LogicalShift.Eon.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Ands.writes_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.Writes Forms.LogicalShift.Ands.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Bics.writes_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.Writes Forms.LogicalShift.Bics.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Bic.writes_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.Writes Forms.LogicalShift.Bic.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.And.writes_ok :
    Forms.LogicalShift.And.data.AllProgs (·.Writes Forms.LogicalShift.And.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Eor.writes_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.Writes Forms.LogicalShift.Eor.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Orr.writes_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.Writes Forms.LogicalShift.Orr.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
