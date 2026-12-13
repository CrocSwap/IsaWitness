module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Csdb.calls_ok :
    Forms.System.Csdb.data.AllProgs (·.Calls Forms.System.Csdb.data.calls) := by
  ck_walk

theorem Forms.System.Clrbhb.calls_ok :
    Forms.System.Clrbhb.data.AllProgs (·.Calls Forms.System.Clrbhb.data.calls) := by
  ck_walk

theorem Forms.System.Dsb.calls_ok :
    Forms.System.Dsb.data.AllProgs (·.Calls Forms.System.Dsb.data.calls) := by
  ck_walk

theorem Forms.System.Dmb.calls_ok :
    Forms.System.Dmb.data.AllProgs (·.Calls Forms.System.Dmb.data.calls) := by
  ck_walk

theorem Forms.System.DsbNxs.calls_ok :
    Forms.System.DsbNxs.data.AllProgs (·.Calls Forms.System.DsbNxs.data.calls) := by
  ck_walk

theorem Forms.System.XpacHint.calls_ok :
    Forms.System.XpacHint.data.AllProgs (·.Calls Forms.System.XpacHint.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
