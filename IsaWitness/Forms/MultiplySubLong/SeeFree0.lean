module
public import IsaWitness.Forms.MultiplySubLong.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_seefree.py): the `hk` premise of Cycle `CensusSee.form_seeFree`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.raiseKinds_seeFree :
    ∀ k ∈ Forms.MultiplySubLong.Umsubl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.MultiplySubLong.Smsubl.raiseKinds_seeFree :
    ∀ k ∈ Forms.MultiplySubLong.Smsubl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end
end IsaWitness.Forms.Impl
