module
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.AddSubImm.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubImm.Sub.calls_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.Calls Forms.AddSubImm.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Add.calls_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.Calls Forms.AddSubImm.Add.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Adds.calls_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.Calls Forms.AddSubImm.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Subs.calls_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.Calls Forms.AddSubImm.Subs.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
