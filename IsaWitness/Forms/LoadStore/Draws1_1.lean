module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Rprfm.drawsSafe_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDEORB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmPost.drawsSafe_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpPre.drawsSafe_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMINB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLARB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPB.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLURB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmU.drawsSafe_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
