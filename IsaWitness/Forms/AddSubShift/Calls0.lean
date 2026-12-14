module
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.AddSubShift.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubShift.Add.calls_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.Calls Forms.AddSubShift.Add.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Adds.calls_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.Calls Forms.AddSubShift.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Sub.calls_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.Calls Forms.AddSubShift.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Subs.calls_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.Calls Forms.AddSubShift.Subs.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
