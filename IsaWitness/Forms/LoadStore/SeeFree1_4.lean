module
public import IsaWitness.Forms.LoadStore.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ldursh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldursh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Sttrb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Sttrb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.PrfmReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.PrfmReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpswPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpswPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrswImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrswImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldtrsw.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtrsw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.St64b.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.St64b.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDADD.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDADD.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrhReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrhReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
