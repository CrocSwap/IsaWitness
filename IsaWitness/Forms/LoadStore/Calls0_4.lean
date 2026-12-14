module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursw.calls_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.Calls Forms.LoadStore.Ldursw.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpOffset.calls_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.Calls Forms.LoadStore.StpOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Prfum.calls_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.Calls Forms.LoadStore.Prfum.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAX.calls_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAX.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmLit.calls_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.Calls Forms.LoadStore.PrfmLit.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPUR.calls_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPUR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWP.calls_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXP.calls_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXRH.calls_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.calls_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAXB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPP.calls_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXR.calls_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXR.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
