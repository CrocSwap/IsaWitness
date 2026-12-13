module
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.AddSubExtend.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubExtend.Sub.calls_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.Calls Forms.AddSubExtend.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Subs.calls_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.Calls Forms.AddSubExtend.Subs.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Adds.calls_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.Calls Forms.AddSubExtend.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Add.calls_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.Calls Forms.AddSubExtend.Add.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
