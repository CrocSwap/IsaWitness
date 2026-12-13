module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDEORH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sturh.drawsSafe_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswReg.drawsSafe_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrh.drawsSafe_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLARH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sturb.drawsSafe_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbReg.drawsSafe_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswOffset.drawsSafe_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
