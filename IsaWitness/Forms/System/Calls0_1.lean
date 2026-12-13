module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Sevl.calls_ok :
    Forms.System.Sevl.data.AllProgs (·.Calls Forms.System.Sevl.data.calls) := by
  ck_walk

theorem Forms.System.Tsb.calls_ok :
    Forms.System.Tsb.data.AllProgs (·.Calls Forms.System.Tsb.data.calls) := by
  ck_walk

theorem Forms.System.Smc.calls_ok :
    Forms.System.Smc.data.AllProgs (·.Calls Forms.System.Smc.data.calls) := by
  ck_walk

theorem Forms.System.Hlt.calls_ok :
    Forms.System.Hlt.data.AllProgs (·.Calls Forms.System.Hlt.data.calls) := by
  ck_walk

theorem Forms.System.Yield.calls_ok :
    Forms.System.Yield.data.AllProgs (·.Calls Forms.System.Yield.data.calls) := by
  ck_walk

theorem Forms.System.Autia.calls_ok :
    Forms.System.Autia.data.AllProgs (·.Calls Forms.System.Autia.data.calls) := by
  ck_walk

theorem Forms.System.Svc.calls_ok :
    Forms.System.Svc.data.AllProgs (·.Calls Forms.System.Svc.data.calls) := by
  ck_walk

theorem Forms.System.Sb.calls_ok :
    Forms.System.Sb.data.AllProgs (·.Calls Forms.System.Sb.data.calls) := by
  ck_walk

theorem Forms.System.Wfi.calls_ok :
    Forms.System.Wfi.data.AllProgs (·.Calls Forms.System.Wfi.data.calls) := by
  ck_walk

theorem Forms.System.Chkfeat.calls_ok :
    Forms.System.Chkfeat.data.AllProgs (·.Calls Forms.System.Chkfeat.data.calls) := by
  ck_walk

theorem Forms.System.Hint.calls_ok :
    Forms.System.Hint.data.AllProgs (·.Calls Forms.System.Hint.data.calls) := by
  ck_walk

theorem Forms.System.Nop.calls_ok :
    Forms.System.Nop.data.AllProgs (·.Calls Forms.System.Nop.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
