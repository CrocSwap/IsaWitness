module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPURSH.writes_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURSH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXR.writes_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPH.writes_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDEOR.writes_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDEOR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrsh.writes_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.Writes Forms.LoadStore.Ldtrsh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrImmPost.writes_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.Writes Forms.LoadStore.StrImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.writes_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMIN.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldra.writes_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.Writes Forms.LoadStore.Ldra.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.writes_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMINB.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
