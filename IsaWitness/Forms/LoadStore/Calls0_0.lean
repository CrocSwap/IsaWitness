module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldtrsb.calls_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.calls_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAXH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmImm.calls_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.Calls Forms.LoadStore.PrfmImm.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldurb.calls_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.Calls Forms.LoadStore.Ldurb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64bv.calls_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.Calls Forms.LoadStore.St64bv.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmPost.calls_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Stnp.calls_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.Calls Forms.LoadStore.Stnp.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldursb.calls_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.Calls Forms.LoadStore.Ldursb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAR.calls_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXP.calls_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPRH.calls_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXRH.calls_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXRH.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
