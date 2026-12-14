module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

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
