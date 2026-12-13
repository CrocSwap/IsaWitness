module
public import IsaWitness.Forms.Divide.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Divide.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Divide.Udiv.writes_ok :
    Forms.Divide.Udiv.data.AllProgs (·.Writes Forms.Divide.Udiv.data.writes) := by
  wk_walk

theorem Forms.Divide.Sdiv.writes_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.Writes Forms.Divide.Sdiv.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
