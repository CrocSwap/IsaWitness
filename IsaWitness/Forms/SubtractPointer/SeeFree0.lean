module
public import IsaWitness.Forms.SubtractPointer.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_seefree.py): the `hk` premise of Cycle `CensusSee.form_seeFree`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SubtractPointer.Subps.raiseKinds_seeFree :
    ∀ k ∈ Forms.SubtractPointer.Subps.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SubtractPointer.Subp.raiseKinds_seeFree :
    ∀ k ∈ Forms.SubtractPointer.Subp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end
end IsaWitness.Forms.Impl
