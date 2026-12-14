module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLLRH.calls_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.calls_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAXB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmPre.calls_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrsbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRB.calls_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttrh.calls_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.Calls Forms.LoadStore.Sttrh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhReg.calls_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.Calls Forms.LoadStore.StrhReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmPost.calls_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.calls_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbReg.calls_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.Calls Forms.LoadStore.StrbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLR.calls_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLLR.calls_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLR.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
