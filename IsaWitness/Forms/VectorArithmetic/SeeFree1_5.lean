module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.UdotVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UdotVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlalIndexedScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.PmulVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.PmulVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlshVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlshVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgeZeroScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgeZeroScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Cmhi.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Cmhi.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqxtunVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqxtunVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.AddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SabdlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SabdlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UmlslVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UmlslVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmulhElementScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
