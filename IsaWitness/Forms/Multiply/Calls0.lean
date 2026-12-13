module
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Multiply.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Multiply.Madd.calls_ok :
    Forms.Multiply.Madd.data.AllProgs (·.Calls Forms.Multiply.Madd.data.calls) := by
  ck_walk

theorem Forms.Multiply.Umaddl.calls_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.Calls Forms.Multiply.Umaddl.data.calls) := by
  ck_walk

theorem Forms.Multiply.Smaddl.calls_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.Calls Forms.Multiply.Smaddl.data.calls) := by
  ck_walk

theorem Forms.Multiply.Umulh.calls_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.Calls Forms.Multiply.Umulh.data.calls) := by
  ck_walk

theorem Forms.Multiply.Smulh.calls_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.Calls Forms.Multiply.Smulh.data.calls) := by
  ck_walk

theorem Forms.Multiply.Msub.calls_ok :
    Forms.Multiply.Msub.data.AllProgs (·.Calls Forms.Multiply.Msub.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
