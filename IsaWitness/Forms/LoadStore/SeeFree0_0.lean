module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ldtrsb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtrsb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMAXH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMAXH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.PrfmImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.PrfmImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldurb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldurb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.St64bv.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.St64bv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrbImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrbImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Stnp.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Stnp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldursb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldursb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDXP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDXP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STXRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STXRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
