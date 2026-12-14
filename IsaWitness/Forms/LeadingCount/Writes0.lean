module
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LeadingCount.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LeadingCount.Clz.writes_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.Writes Forms.LeadingCount.Clz.data.writes) := by
  wk_walk

theorem Forms.LeadingCount.Cls.writes_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.Writes Forms.LeadingCount.Cls.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
