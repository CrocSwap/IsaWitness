module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Atomic.LDEORH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDEORH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Sturh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Sturh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrswReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrswReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldtrh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtrh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDLARH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDLARH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STXRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STXRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Sturb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Sturb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrbReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrbReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STXP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STXP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpswOffset.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpswOffset.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPR_WB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPR_WB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STLXR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STLXR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
