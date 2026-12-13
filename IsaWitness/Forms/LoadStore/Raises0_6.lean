module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDEORH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEORH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sturh.raiseKinds_ok :
    Forms.LoadStore.Sturh.data.AllProgs
      (·.Raises Forms.LoadStore.Sturh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswReg.raiseKinds_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrh.raiseKinds_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLARH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARH.raises_ok :
    Forms.LoadStore.Ordered.LDLARH.data.raises = false →
      Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sturb.raiseKinds_ok :
    Forms.LoadStore.Sturb.data.AllProgs
      (·.Raises Forms.LoadStore.Sturb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbReg.raiseKinds_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswOffset.raiseKinds_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPR_WB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXR.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
