module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDSETP.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ld64b.raiseKinds_ok :
    Forms.LoadStore.Ld64b.data.AllProgs
      (·.Raises Forms.LoadStore.Ld64b.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmU.raiseKinds_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmU.raises_ok :
    Forms.LoadStore.LdrImmU.data.raises = false →
      Forms.LoadStore.LdrImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.raises_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CASB.raiseKinds_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CASB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmPre.raiseKinds_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64bv0.raiseKinds_ok :
    Forms.LoadStore.St64bv0.data.AllProgs
      (·.Raises Forms.LoadStore.St64bv0.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswPost.raiseKinds_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLUR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLUR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLUR.raises_ok :
    Forms.LoadStore.Ordered.STLUR.data.raises = false →
      Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRB.raises_ok :
    Forms.LoadStore.Ordered.STLLRB.data.raises = false →
      Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
