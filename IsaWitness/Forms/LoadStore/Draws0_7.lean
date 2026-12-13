module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPURSH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPH.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDEOR.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrsh.drawsSafe_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrImmPost.drawsSafe_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMIN.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldra.drawsSafe_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMINB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
