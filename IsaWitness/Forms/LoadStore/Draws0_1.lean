module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.StrImmU.drawsSafe_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMINH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmU.drawsSafe_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpOffset.drawsSafe_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswLit.drawsSafe_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbReg.drawsSafe_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttr.drawsSafe_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CASH.drawsSafe_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpPre.drawsSafe_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDARH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
