module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursw.raiseKinds_ok :
    Forms.LoadStore.Ldursw.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursw.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StpOffset.raiseKinds_ok :
    Forms.LoadStore.StpOffset.data.AllProgs
      (·.Raises Forms.LoadStore.StpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Prfum.raiseKinds_ok :
    Forms.LoadStore.Prfum.data.AllProgs
      (·.Raises Forms.LoadStore.Prfum.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Prfum.raises_ok :
    Forms.LoadStore.Prfum.data.raises = false →
      Forms.LoadStore.Prfum.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAX.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmLit.raiseKinds_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmLit.raises_ok :
    Forms.LoadStore.PrfmLit.data.raises = false →
      Forms.LoadStore.PrfmLit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPUR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.raises_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.raises = false →
      Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWP.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.raises_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.raises = false →
      Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAXB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPP.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXR.raises_ok :
    Forms.LoadStore.Exclusive.LDXR.data.raises = false →
      Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
