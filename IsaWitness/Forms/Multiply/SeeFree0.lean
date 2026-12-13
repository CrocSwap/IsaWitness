module
public import IsaWitness.Forms.Multiply.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Multiply.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Multiply.Madd.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Madd.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Multiply.Umaddl.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Umaddl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Multiply.Smaddl.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Smaddl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Multiply.Umulh.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Umulh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Multiply.Smulh.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Smulh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Multiply.Msub.raiseKinds_seeFree :
    ∀ k ∈ Forms.Multiply.Msub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
