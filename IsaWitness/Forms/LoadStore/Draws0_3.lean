module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLURH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrReg.drawsSafe_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmU.drawsSafe_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldnp.drawsSafe_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMINH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
