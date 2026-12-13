module
public import IsaWitness.Forms.Sve.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Sve.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Sve.Cntd.raiseKinds_seeFree :
    ∀ k ∈ Forms.Sve.Cntd.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
