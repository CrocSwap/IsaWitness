module
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpUnsigned.Ldr.writes_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.Writes Forms.SimdFpUnsigned.Ldr.data.writes) := by
  wk_walk

theorem Forms.SimdFpUnsigned.Str.writes_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.Writes Forms.SimdFpUnsigned.Str.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
