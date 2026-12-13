module
public import IsaWitness.Forms.LogicalShift.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.LogicalShift.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.LogicalShift.Orn.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Orn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Eon.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Eon.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Ands.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Ands.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Bics.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Bics.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Bic.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Bic.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.And.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.And.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Eor.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Eor.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.LogicalShift.Orr.raiseKinds_seeFree :
    ∀ k ∈ Forms.LogicalShift.Orr.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
