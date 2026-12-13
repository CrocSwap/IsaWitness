module
public import IsaWitness.Forms.Divide.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Divide.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Divide.Udiv.calls_ok :
    Forms.Divide.Udiv.data.AllProgs (·.Calls Forms.Divide.Udiv.data.calls) := by
  ck_walk

theorem Forms.Divide.Sdiv.calls_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.Calls Forms.Divide.Sdiv.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
