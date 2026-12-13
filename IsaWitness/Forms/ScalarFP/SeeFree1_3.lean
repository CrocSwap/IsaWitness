module
public import IsaWitness.Forms.ScalarFP.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.ScalarFP.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.raiseKinds_seeFree :
    ∀ k ∈ Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
