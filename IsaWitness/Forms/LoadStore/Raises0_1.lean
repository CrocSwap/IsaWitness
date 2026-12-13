module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.StrImmU.raiseKinds_ok :
    Forms.LoadStore.StrImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrImmU.raises_ok :
    Forms.LoadStore.StrImmU.data.raises = false →
      Forms.LoadStore.StrImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMINH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmU.raiseKinds_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmU.raises_ok :
    Forms.LoadStore.LdrbImmU.data.raises = false →
      Forms.LoadStore.LdrbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdpOffset.raiseKinds_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs
      (·.Raises Forms.LoadStore.LdpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.raises_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.raises = false →
      Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswLit.raiseKinds_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswLit.raises_ok :
    Forms.LoadStore.LdrswLit.data.raises = false →
      Forms.LoadStore.LdrswLit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrsbReg.raiseKinds_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttr.raiseKinds_ok :
    Forms.LoadStore.Sttr.data.AllProgs
      (·.Raises Forms.LoadStore.Sttr.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CASH.raiseKinds_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CASH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StpPre.raiseKinds_ok :
    Forms.LoadStore.StpPre.data.AllProgs
      (·.Raises Forms.LoadStore.StpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDARH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARH.raises_ok :
    Forms.LoadStore.Ordered.LDARH.data.raises = false →
      Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
