module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLURH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLURH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURH.raises_ok :
    Forms.LoadStore.Ordered.STLURH.data.raises = false →
      Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrReg.raiseKinds_ok :
    Forms.LoadStore.LdrReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.raises_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRB.raises_ok :
    Forms.LoadStore.Ordered.STLRB.data.raises = false →
      Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrbImmU.raiseKinds_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmU.raises_ok :
    Forms.LoadStore.StrbImmU.data.raises = false →
      Forms.LoadStore.StrbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldnp.raiseKinds_ok :
    Forms.LoadStore.Ldnp.data.AllProgs
      (·.Raises Forms.LoadStore.Ldnp.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMINH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXRH.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
