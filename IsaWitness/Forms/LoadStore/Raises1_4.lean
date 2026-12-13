module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursh.raiseKinds_ok :
    Forms.LoadStore.Ldursh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttrb.raiseKinds_ok :
    Forms.LoadStore.Sttrb.data.AllProgs
      (·.Raises Forms.LoadStore.Sttrb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmReg.raiseKinds_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmReg.raises_ok :
    Forms.LoadStore.PrfmReg.data.raises = false →
      Forms.LoadStore.PrfmReg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrImmPre.raiseKinds_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswPre.raiseKinds_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrsw.raiseKinds_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsw.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64b.raiseKinds_ok :
    Forms.LoadStore.St64b.data.AllProgs
      (·.Raises Forms.LoadStore.St64b.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDADD.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADD.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRH.raises_ok :
    Forms.LoadStore.Ordered.STLRH.data.raises = false →
      Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrhReg.raiseKinds_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhReg.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
