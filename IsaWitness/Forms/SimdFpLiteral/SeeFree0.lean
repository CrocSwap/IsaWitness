module
public import IsaWitness.Forms.SimdFpLiteral.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpLiteral.Table0`
(gen_seefree.py): the `hk` premise of Cycle `CensusSee.form_seeFree`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpLiteral.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpLiteral.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end
end IsaWitness.Forms.Impl
