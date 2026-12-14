module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDEORH.calls_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEORH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sturh.calls_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.Calls Forms.LoadStore.Sturh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswReg.calls_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.Calls Forms.LoadStore.LdrswReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrh.calls_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.Calls Forms.LoadStore.Ldtrh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLARH.calls_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLARH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXRB.calls_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sturb.calls_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.Calls Forms.LoadStore.Sturb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbReg.calls_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.Calls Forms.LoadStore.LdrbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXP.calls_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswOffset.calls_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.Calls Forms.LoadStore.LdpswOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.calls_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPR_WB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXR.calls_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXR.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
