module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CAS.drawsSafe_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDARB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldurh.drawsSafe_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDADDB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSET.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLAR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmU.drawsSafe_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpPost.drawsSafe_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmU.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmU.drawsSafe_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
