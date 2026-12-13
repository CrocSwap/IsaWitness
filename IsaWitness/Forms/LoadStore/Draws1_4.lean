module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursh.drawsSafe_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttrb.drawsSafe_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmReg.drawsSafe_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrImmPre.drawsSafe_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswPre.drawsSafe_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrsw.drawsSafe_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64b.drawsSafe_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDADD.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhReg.drawsSafe_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
