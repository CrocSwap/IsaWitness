module
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdFpRegister.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpRegister.Ldr.writes_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.Writes Forms.SimdFpRegister.Ldr.data.writes) := by
  wk_walk

theorem Forms.SimdFpRegister.Str.writes_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.Writes Forms.SimdFpRegister.Str.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
