module
public import IsaWitness.Forms.LeadingCount.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LeadingCount.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LeadingCount.Clz.raiseKinds_seeFree :
    ∀ k ∈ Forms.LeadingCount.Clz.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LeadingCount.Cls.raiseKinds_seeFree :
    ∀ k ∈ Forms.LeadingCount.Cls.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
