module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLLRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRH.raises_ok :
    Forms.LoadStore.Ordered.STLLRH.data.raises = false →
      Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAXB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttrh.raiseKinds_ok :
    Forms.LoadStore.Sttrh.data.AllProgs
      (·.Raises Forms.LoadStore.Sttrh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhReg.raiseKinds_ok :
    Forms.LoadStore.StrhReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrhReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.raises_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrbReg.raiseKinds_ok :
    Forms.LoadStore.StrbReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLR.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLR.raises_ok :
    Forms.LoadStore.Ordered.STLLR.data.raises = false →
      Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
