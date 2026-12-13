module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDSETP.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ld64b.drawsSafe_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmU.drawsSafe_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CASB.drawsSafe_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmPre.drawsSafe_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64bv0.drawsSafe_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRP.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswPost.drawsSafe_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLUR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLLRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
