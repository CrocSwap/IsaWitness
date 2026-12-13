module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldtrsb.drawsSafe_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmImm.drawsSafe_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldurb.drawsSafe_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64bv.drawsSafe_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmPost.drawsSafe_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Stnp.drawsSafe_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldursb.drawsSafe_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
