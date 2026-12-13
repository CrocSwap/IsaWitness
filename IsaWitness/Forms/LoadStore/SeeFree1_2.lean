module
public import IsaWitness.Forms.LoadStore.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Stur.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Stur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldur.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSETB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSETB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldtr.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPURB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPURB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdpPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdpPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrbImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrbImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrswImmU.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrswImmU.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.LDAPRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrswImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrswImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
