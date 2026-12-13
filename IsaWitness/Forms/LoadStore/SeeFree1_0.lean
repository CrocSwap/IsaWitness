module
public import IsaWitness.Forms.LoadStore.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ordered.STLLRH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLLRH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPURSB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPURSB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMAXB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMAXB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrsbImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrsbImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDCLRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDCLRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Sttrh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Sttrh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrhReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrhReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrbImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrbImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDAXRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDAXRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrbReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrbReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDCLR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDCLR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLLR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLLR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
