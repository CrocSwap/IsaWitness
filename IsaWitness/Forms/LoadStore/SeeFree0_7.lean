module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Ordered.LDAPURSH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.LDAPURSH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STXR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STXR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.SWPH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.SWPH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDEOR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDEOR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldtrsh.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtrsh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrImmPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrImmPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDUMIN.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDUMIN.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldra.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldra.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMINB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMINB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
