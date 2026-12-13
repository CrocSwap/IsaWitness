module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ordered.LDAPR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.CAS.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.CAS.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDARB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDARB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldurh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldurh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDADDB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDADDB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSET.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSET.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDLAR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDLAR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrhImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrhImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StpPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StpPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPURSW.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPURSW.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrsbImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrsbImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrshImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrshImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
