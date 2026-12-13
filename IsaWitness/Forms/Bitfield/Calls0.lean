module
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Bitfield.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Bitfield.Bfm.calls_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.Calls Forms.Bitfield.Bfm.data.calls) := by
  ck_walk

theorem Forms.Bitfield.Sbfm.calls_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.Calls Forms.Bitfield.Sbfm.data.calls) := by
  ck_walk

theorem Forms.Bitfield.Ubfm.calls_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.Calls Forms.Bitfield.Ubfm.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
