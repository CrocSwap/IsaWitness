module
public import IsaWitness.Forms.Extract.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Extract.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Extract.Extr.writes_ok :
    Forms.Extract.Extr.data.AllProgs (·.Writes Forms.Extract.Extr.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
