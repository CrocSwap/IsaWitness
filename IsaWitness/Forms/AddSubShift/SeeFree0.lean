module
public import IsaWitness.Forms.AddSubShift.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.AddSubShift.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.AddSubShift.Add.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubShift.Add.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubShift.Adds.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubShift.Adds.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubShift.Sub.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubShift.Sub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubShift.Subs.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubShift.Subs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
