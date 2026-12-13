module
public import IsaWitness.Forms.SimdFpOrdered.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_seefree.py): the `hk` premise of Cycle `CensusSee.form_seeFree`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpOrdered.Stlur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpOrdered.Ldapur.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpOrdered.Ldapur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end
end IsaWitness.Forms.Impl
