module
public import IsaWitness.Forms.Crc.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Crc.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Crc.Crc32c.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crc.Crc32c.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crc.Crc32.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crc.Crc32.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
