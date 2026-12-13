module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Stur.raiseKinds_ok :
    Forms.LoadStore.Stur.data.AllProgs
      (·.Raises Forms.LoadStore.Stur.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldur.raiseKinds_ok :
    Forms.LoadStore.Ldur.data.AllProgs
      (·.Raises Forms.LoadStore.Ldur.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSETB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtr.raiseKinds_ok :
    Forms.LoadStore.Ldtr.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtr.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.raises_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdpPost.raiseKinds_ok :
    Forms.LoadStore.LdpPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR.raises_ok :
    Forms.LoadStore.Ordered.STLR.data.raises = false →
      Forms.LoadStore.Ordered.STLR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmU.raiseKinds_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmU.raises_ok :
    Forms.LoadStore.LdrswImmU.data.raises = false →
      Forms.LoadStore.LdrswImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.raises_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrReg.raiseKinds_ok :
    Forms.LoadStore.StrReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrReg.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
