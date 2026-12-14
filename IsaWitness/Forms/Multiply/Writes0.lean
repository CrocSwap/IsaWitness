module
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Multiply.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Multiply.Madd.writes_ok :
    Forms.Multiply.Madd.data.AllProgs (·.Writes Forms.Multiply.Madd.data.writes) := by
  wk_walk

theorem Forms.Multiply.Umaddl.writes_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.Writes Forms.Multiply.Umaddl.data.writes) := by
  wk_walk

theorem Forms.Multiply.Smaddl.writes_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.Writes Forms.Multiply.Smaddl.data.writes) := by
  wk_walk

theorem Forms.Multiply.Umulh.writes_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.Writes Forms.Multiply.Umulh.data.writes) := by
  wk_walk

theorem Forms.Multiply.Smulh.writes_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.Writes Forms.Multiply.Smulh.data.writes) := by
  wk_walk

theorem Forms.Multiply.Msub.writes_ok :
    Forms.Multiply.Msub.data.AllProgs (·.Writes Forms.Multiply.Msub.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
