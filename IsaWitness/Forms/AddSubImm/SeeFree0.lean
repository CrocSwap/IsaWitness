module
public import IsaWitness.Forms.AddSubImm.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.AddSubImm.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.AddSubImm.Sub.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubImm.Sub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubImm.Add.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubImm.Add.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubImm.Adds.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubImm.Adds.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubImm.Subs.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubImm.Subs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
