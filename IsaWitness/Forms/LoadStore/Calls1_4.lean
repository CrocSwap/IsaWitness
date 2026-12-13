module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursh.calls_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.Calls Forms.LoadStore.Ldursh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttrb.calls_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.Calls Forms.LoadStore.Sttrb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmReg.calls_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.Calls Forms.LoadStore.PrfmReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrImmPre.calls_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswPre.calls_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.Calls Forms.LoadStore.LdpswPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmPost.calls_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrswImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrsw.calls_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsw.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64b.calls_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.Calls Forms.LoadStore.St64b.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDADD.calls_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADD.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLRH.calls_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhReg.calls_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.Calls Forms.LoadStore.LdrhReg.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
