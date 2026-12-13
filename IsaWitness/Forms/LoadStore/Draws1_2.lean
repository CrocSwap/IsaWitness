module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Stur.drawsSafe_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldur.drawsSafe_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSETB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtr.drawsSafe_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpPost.drawsSafe_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmU.drawsSafe_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrReg.drawsSafe_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
