module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDADDH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrb.drawsSafe_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmPre.drawsSafe_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSETH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLR_WB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAX.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshReg.drawsSafe_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMIN.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrLit.drawsSafe_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
