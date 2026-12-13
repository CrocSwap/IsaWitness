module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ldursw.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldursw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StpOffset.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StpOffset.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Prfum.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Prfum.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMAX.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMAX.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.PrfmLit.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.PrfmLit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPUR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPUR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.SWP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.SWP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDAXP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDAXP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDXRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDXRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMAXB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMAXB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.SWPP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.SWPP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDXR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDXR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
