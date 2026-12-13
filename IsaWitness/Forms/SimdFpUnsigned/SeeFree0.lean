module
public import IsaWitness.Forms.SimdFpUnsigned.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdFpUnsigned.Ldr.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpUnsigned.Ldr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpUnsigned.Str.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpUnsigned.Str.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
