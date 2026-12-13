module
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.AddSubImm.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubImm.Sub.writes_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.Writes Forms.AddSubImm.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Add.writes_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.Writes Forms.AddSubImm.Add.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Adds.writes_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.Writes Forms.AddSubImm.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Subs.writes_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.Writes Forms.AddSubImm.Subs.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
