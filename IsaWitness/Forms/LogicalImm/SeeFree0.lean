module
public import IsaWitness.Forms.LogicalImm.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LogicalImm.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LogicalImm.Eor.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalImm.Eor.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalImm.And.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalImm.And.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalImm.Orr.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalImm.Orr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalImm.Ands.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalImm.Ands.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
