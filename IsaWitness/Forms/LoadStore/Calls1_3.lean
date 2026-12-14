module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDSETP.calls_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ld64b.calls_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.Calls Forms.LoadStore.Ld64b.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmPre.calls_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmU.calls_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURH.calls_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CASB.calls_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CASB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmPre.calls_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrhImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64bv0.calls_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.Calls Forms.LoadStore.St64bv0.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRP.calls_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswPost.calls_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.Calls Forms.LoadStore.LdpswPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLUR.calls_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLUR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLLRB.calls_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLRB.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
