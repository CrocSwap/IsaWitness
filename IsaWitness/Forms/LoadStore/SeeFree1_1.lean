module
public import IsaWitness.Forms.LoadStore.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Rprfm.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Rprfm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDEORB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDEORB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrhImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrhImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrshImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrshImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STLXP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STLXP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMAXH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMAXH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMINB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMINB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDLARB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDLARB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.SWPB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.SWPB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLURB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLURB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrhImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrhImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
