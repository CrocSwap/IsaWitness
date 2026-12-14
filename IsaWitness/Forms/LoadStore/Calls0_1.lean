module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.StrImmU.calls_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.Calls Forms.LoadStore.StrImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMINH.calls_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMINH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmPost.calls_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrsbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmU.calls_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpOffset.calls_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.Calls Forms.LoadStore.LdpOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXRB.calls_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswLit.calls_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.Calls Forms.LoadStore.LdrswLit.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbReg.calls_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.Calls Forms.LoadStore.LdrsbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttr.calls_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.Calls Forms.LoadStore.Sttr.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CASH.calls_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CASH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpPre.calls_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.Calls Forms.LoadStore.StpPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDARH.calls_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDARH.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
