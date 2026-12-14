module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Conditional.CcmpReg.calls_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.Calls Forms.Conditional.CcmpReg.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmnImm.calls_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.Calls Forms.Conditional.CcmnImm.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csinv.calls_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.Calls Forms.Conditional.Csinv.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csneg.calls_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.Calls Forms.Conditional.Csneg.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csinc.calls_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.Calls Forms.Conditional.Csinc.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csel.calls_ok :
    Forms.Conditional.Csel.data.AllProgs (·.Calls Forms.Conditional.Csel.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmpImm.calls_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.Calls Forms.Conditional.CcmpImm.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmnReg.calls_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.Calls Forms.Conditional.CcmnReg.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
