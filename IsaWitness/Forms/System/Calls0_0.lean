module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.PacibHint.calls_ok :
    Forms.System.PacibHint.data.AllProgs (·.Calls Forms.System.PacibHint.data.calls) := by
  ck_walk

theorem Forms.System.Autib.calls_ok :
    Forms.System.Autib.data.AllProgs (·.Calls Forms.System.Autib.data.calls) := by
  ck_walk

theorem Forms.System.Wfe.calls_ok :
    Forms.System.Wfe.data.AllProgs (·.Calls Forms.System.Wfe.data.calls) := by
  ck_walk

theorem Forms.System.Sev.calls_ok :
    Forms.System.Sev.data.AllProgs (·.Calls Forms.System.Sev.data.calls) := by
  ck_walk

theorem Forms.System.Udf.calls_ok :
    Forms.System.Udf.data.AllProgs (·.Calls Forms.System.Udf.data.calls) := by
  ck_walk

theorem Forms.System.Psb.calls_ok :
    Forms.System.Psb.data.AllProgs (·.Calls Forms.System.Psb.data.calls) := by
  ck_walk

theorem Forms.System.Brk.calls_ok :
    Forms.System.Brk.data.AllProgs (·.Calls Forms.System.Brk.data.calls) := by
  ck_walk

theorem Forms.System.Isb.calls_ok :
    Forms.System.Isb.data.AllProgs (·.Calls Forms.System.Isb.data.calls) := by
  ck_walk

theorem Forms.System.PaciaHint.calls_ok :
    Forms.System.PaciaHint.data.AllProgs (·.Calls Forms.System.PaciaHint.data.calls) := by
  ck_walk

theorem Forms.System.Hvc.calls_ok :
    Forms.System.Hvc.data.AllProgs (·.Calls Forms.System.Hvc.data.calls) := by
  ck_walk

theorem Forms.System.Esb.calls_ok :
    Forms.System.Esb.data.AllProgs (·.Calls Forms.System.Esb.data.calls) := by
  ck_walk

theorem Forms.System.Dgh.calls_ok :
    Forms.System.Dgh.data.AllProgs (·.Calls Forms.System.Dgh.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
