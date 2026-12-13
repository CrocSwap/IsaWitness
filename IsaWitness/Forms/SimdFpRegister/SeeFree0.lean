module
public import IsaWitness.Forms.SimdFpRegister.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpRegister.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdFpRegister.Ldr.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpRegister.Ldr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpRegister.Str.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpRegister.Str.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
