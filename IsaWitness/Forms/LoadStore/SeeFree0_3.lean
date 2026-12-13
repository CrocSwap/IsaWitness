module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ordered.STLURH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLURH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrhImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrhImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDAXRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDAXRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrbImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrbImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldnp.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldnp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDCLRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDCLRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMINH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMINH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STLXRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STLXRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
