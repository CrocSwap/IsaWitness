module
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LeadingCount.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LeadingCount.Clz.calls_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.Calls Forms.LeadingCount.Clz.data.calls) := by
  ck_walk

theorem Forms.LeadingCount.Cls.calls_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.Calls Forms.LeadingCount.Cls.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
