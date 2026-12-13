module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Stur.calls_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.Calls Forms.LoadStore.Stur.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldur.calls_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.Calls Forms.LoadStore.Ldur.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSETB.calls_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtr.calls_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.Calls Forms.LoadStore.Ldtr.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURB.calls_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpPost.calls_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.Calls Forms.LoadStore.LdpPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmPre.calls_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLR.calls_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmU.calls_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrswImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPRB.calls_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmPre.calls_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrswImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrReg.calls_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.Calls Forms.LoadStore.StrReg.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
