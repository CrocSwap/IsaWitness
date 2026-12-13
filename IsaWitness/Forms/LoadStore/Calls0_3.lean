module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLURH.calls_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLURH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrReg.calls_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.Calls Forms.LoadStore.LdrReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmPost.calls_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.calls_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLRB.calls_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmU.calls_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.Calls Forms.LoadStore.StrbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldnp.calls_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.Calls Forms.LoadStore.Ldnp.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRH.calls_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMINH.calls_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMINH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmPre.calls_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmPost.calls_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXRH.calls_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXRH.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
