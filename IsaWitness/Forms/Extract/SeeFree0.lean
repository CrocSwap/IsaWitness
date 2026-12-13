module
public import IsaWitness.Forms.Extract.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Extract.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Extract.Extr.raiseKinds_seeFree :
    ∀ k ∈ Forms.Extract.Extr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
