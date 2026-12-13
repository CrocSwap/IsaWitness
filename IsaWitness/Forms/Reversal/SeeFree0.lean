module
public import IsaWitness.Forms.Reversal.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Reversal.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Reversal.Rev32.raiseKinds_seeFree :
    ∀ k ∈ Forms.Reversal.Rev32.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Reversal.Rev16.raiseKinds_seeFree :
    ∀ k ∈ Forms.Reversal.Rev16.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Reversal.Rbit.raiseKinds_seeFree :
    ∀ k ∈ Forms.Reversal.Rbit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Reversal.Rev.raiseKinds_seeFree :
    ∀ k ∈ Forms.Reversal.Rev.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
