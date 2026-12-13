module
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.AddSubShift.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubShift.Add.writes_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.Writes Forms.AddSubShift.Add.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Adds.writes_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.Writes Forms.AddSubShift.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Sub.writes_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.Writes Forms.AddSubShift.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Subs.writes_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.Writes Forms.AddSubShift.Subs.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
