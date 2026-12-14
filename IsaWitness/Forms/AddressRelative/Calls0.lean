module
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.AddressRelative.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddressRelative.Adrp.calls_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.Calls Forms.AddressRelative.Adrp.data.calls) := by
  ck_walk

theorem Forms.AddressRelative.Adr.calls_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.Calls Forms.AddressRelative.Adr.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
