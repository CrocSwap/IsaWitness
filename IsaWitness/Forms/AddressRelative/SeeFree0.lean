module
public import IsaWitness.Forms.AddressRelative.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.AddressRelative.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.AddressRelative.Adrp.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddressRelative.Adrp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddressRelative.Adr.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddressRelative.Adr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
