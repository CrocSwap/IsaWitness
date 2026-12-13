module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPR.raises_ok :
    Forms.LoadStore.Ordered.LDAPR.data.raises = false →
      Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CAS.raiseKinds_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CAS.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDARB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARB.raises_ok :
    Forms.LoadStore.Ordered.LDARB.data.raises = false →
      Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldurh.raiseKinds_ok :
    Forms.LoadStore.Ldurh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldurh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDADDB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADDB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSET.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSET.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLAR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLAR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLAR.raises_ok :
    Forms.LoadStore.Ordered.LDLAR.data.raises = false →
      Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrhImmU.raiseKinds_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmU.raises_ok :
    Forms.LoadStore.StrhImmU.data.raises = false →
      Forms.LoadStore.StrhImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StpPost.raiseKinds_ok :
    Forms.LoadStore.StpPost.data.AllProgs
      (·.Raises Forms.LoadStore.StpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSW.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmU.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmU.raises_ok :
    Forms.LoadStore.LdrsbImmU.data.raises = false →
      Forms.LoadStore.LdrsbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmU.raiseKinds_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmU.raises_ok :
    Forms.LoadStore.LdrshImmU.data.raises = false →
      Forms.LoadStore.LdrshImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
