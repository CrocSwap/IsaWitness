module
public import IsaWitness.Forms.System.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.System.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.System.Csdb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Csdb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Clrbhb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Clrbhb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Dsb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Dsb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Dmb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Dmb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.DsbNxs.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.DsbNxs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.XpacHint.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.XpacHint.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
