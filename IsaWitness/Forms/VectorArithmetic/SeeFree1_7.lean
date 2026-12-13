module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.MlaVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.MlaVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Raddhn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Raddhn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqrshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqrshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SliScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SliScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ssubl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ssubl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Smmla.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Smmla.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Saddlp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Saddlp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmltZero.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmltZero.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmulhElementVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmulhElementVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
