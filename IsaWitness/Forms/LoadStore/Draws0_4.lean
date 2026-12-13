module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursw.drawsSafe_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpOffset.drawsSafe_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Prfum.drawsSafe_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAX.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmLit.drawsSafe_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPUR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWP.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPP.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
