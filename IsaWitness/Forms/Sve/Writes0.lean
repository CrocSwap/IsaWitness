module
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Sve.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Sve.Cntd.writes_ok :
    Forms.Sve.Cntd.data.AllProgs (·.Writes Forms.Sve.Cntd.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
