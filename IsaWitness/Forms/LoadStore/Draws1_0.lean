module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLLRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttrh.drawsSafe_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhReg.drawsSafe_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbReg.drawsSafe_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLR.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLLR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
