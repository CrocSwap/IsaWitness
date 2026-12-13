module
public import IsaWitness.Forms.Bitfield.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Bitfield.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Bitfield.Bfm.raiseKinds_seeFree :
    ∀ k ∈ Forms.Bitfield.Bfm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Bitfield.Sbfm.raiseKinds_seeFree :
    ∀ k ∈ Forms.Bitfield.Sbfm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Bitfield.Ubfm.raiseKinds_seeFree :
    ∀ k ∈ Forms.Bitfield.Ubfm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
