module
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.AddressRelative.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddressRelative.Adrp.writes_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.Writes Forms.AddressRelative.Adrp.data.writes) := by
  wk_walk

theorem Forms.AddressRelative.Adr.writes_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.Writes Forms.AddressRelative.Adr.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
