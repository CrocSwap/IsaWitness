module
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Crc.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crc.Crc32c.calls_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.Calls Forms.Crc.Crc32c.data.calls) := by
  ck_walk

theorem Forms.Crc.Crc32.calls_ok :
    Forms.Crc.Crc32.data.AllProgs (·.Calls Forms.Crc.Crc32.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
