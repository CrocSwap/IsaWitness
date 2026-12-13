module
public import IsaWitness.Forms.Cssc.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Cssc.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Cssc.Umin.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Umin.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Smax.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Smax.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Smin.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Smin.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Abs.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Abs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Cnt.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Cnt.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Ctz.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Ctz.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Cssc.Umax.raiseKinds_seeFree :
    ∀ k ∈ Forms.Cssc.Umax.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
