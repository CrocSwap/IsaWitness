module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPURSH.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXR.calls_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPH.calls_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDEOR.calls_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEOR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrsh.calls_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrImmPost.calls_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMIN.calls_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMIN.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldra.calls_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.Calls Forms.LoadStore.Ldra.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMINB.calls_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMINB.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
