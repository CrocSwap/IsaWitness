module
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Crc.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crc.Crc32c.writes_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.Writes Forms.Crc.Crc32c.data.writes) := by
  wk_walk

theorem Forms.Crc.Crc32.writes_ok :
    Forms.Crc.Crc32.data.AllProgs (·.Writes Forms.Crc.Crc32.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
