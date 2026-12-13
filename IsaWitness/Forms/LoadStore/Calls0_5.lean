module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDADDH.calls_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADDH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmPre.calls_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrshImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXRB.calls_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrb.calls_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.Calls Forms.LoadStore.Ldtrb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmPre.calls_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSETH.calls_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXR.calls_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLR_WB.calls_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLR_WB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAX.calls_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAX.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshReg.calls_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.Calls Forms.LoadStore.LdrshReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMIN.calls_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMIN.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrLit.calls_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.Calls Forms.LoadStore.LdrLit.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
