module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDADDH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADDH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrb.raiseKinds_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmPre.raiseKinds_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSETH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.raises_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLR_WB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAX.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshReg.raiseKinds_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMIN.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrLit.raiseKinds_ok :
    Forms.LoadStore.LdrLit.data.AllProgs
      (·.Raises Forms.LoadStore.LdrLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrLit.raises_ok :
    Forms.LoadStore.LdrLit.data.raises = false →
      Forms.LoadStore.LdrLit.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
