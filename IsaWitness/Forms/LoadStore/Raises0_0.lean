module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldtrsb.raiseKinds_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAXH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmImm.raiseKinds_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmImm.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmImm.raises_ok :
    Forms.LoadStore.PrfmImm.data.raises = false →
      Forms.LoadStore.PrfmImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldurb.raiseKinds_ok :
    Forms.LoadStore.Ldurb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldurb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64bv.raiseKinds_ok :
    Forms.LoadStore.St64bv.data.AllProgs
      (·.Raises Forms.LoadStore.St64bv.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmPost.raiseKinds_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Stnp.raiseKinds_ok :
    Forms.LoadStore.Stnp.data.AllProgs
      (·.Raises Forms.LoadStore.Stnp.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldursb.raiseKinds_ok :
    Forms.LoadStore.Ldursb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAR.raises_ok :
    Forms.LoadStore.Ordered.LDAR.data.raises = false →
      Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.raises_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXRH.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
