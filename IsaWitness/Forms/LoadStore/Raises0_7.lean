module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPURSH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSH.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPH.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDEOR.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEOR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrsh.raiseKinds_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrImmPost.raiseKinds_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMIN.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldra.raiseKinds_ok :
    Forms.LoadStore.Ldra.data.AllProgs
      (·.Raises Forms.LoadStore.Ldra.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMINB.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
