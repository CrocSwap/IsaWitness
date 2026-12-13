module
public import IsaWitness.Forms.LoadStore.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LoadStore.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LoadStore.Atomic.LDADDH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDADDH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrshImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrshImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.STLXRB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.STLXRB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ldtrb.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ldtrb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.StrbImmPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.StrbImmPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSETH.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSETH.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Exclusive.LDAXR.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Exclusive.LDAXR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Ordered.STLR_WB.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Ordered.STLR_WB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMAX.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMAX.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrshReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrshReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.Atomic.LDSMIN.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.Atomic.LDSMIN.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LoadStore.LdrLit.raiseKinds_seeFree :
    ∀ k ∈ Forms.LoadStore.LdrLit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
