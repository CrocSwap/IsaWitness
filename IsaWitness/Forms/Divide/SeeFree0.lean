module
public import IsaWitness.Forms.Divide.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Divide.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Divide.Udiv.raiseKinds_seeFree :
    ∀ k ∈ Forms.Divide.Udiv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Divide.Sdiv.raiseKinds_seeFree :
    ∀ k ∈ Forms.Divide.Sdiv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
