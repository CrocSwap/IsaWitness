module
public import IsaWitness.Forms.LoadStore.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Atomic.LDSETP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSETP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ld64b.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ld64b.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrhImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrhImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPURH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPURH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.CASB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.CASB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrhImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrhImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.St64bv0.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.St64bv0.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDCLRP.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDCLRP.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpswPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpswPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLUR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLUR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLLRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLLRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
