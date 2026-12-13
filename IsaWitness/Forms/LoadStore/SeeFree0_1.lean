module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.StrImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMINH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMINH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrsbImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrsbImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrbImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrbImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpOffset.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpOffset.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDXRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDXRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrswLit.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrswLit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrsbReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrsbReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Sttr.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Sttr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.CASH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.CASH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StpPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StpPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDARH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDARH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
