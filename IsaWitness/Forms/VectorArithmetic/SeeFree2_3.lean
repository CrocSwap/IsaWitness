module
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table2` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SrshrScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrshrScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UsdotVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsdotVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Umaxp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Umaxp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmlalVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmlalVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmltZeroScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmltZeroScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
