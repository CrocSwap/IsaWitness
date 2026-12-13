module
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.AddSubExtend.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubExtend.Sub.writes_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.Writes Forms.AddSubExtend.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Subs.writes_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.Writes Forms.AddSubExtend.Subs.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Adds.writes_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.Writes Forms.AddSubExtend.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Add.writes_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.Writes Forms.AddSubExtend.Add.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
