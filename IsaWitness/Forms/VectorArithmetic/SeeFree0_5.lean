module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SabalVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SabalVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmullIndexedScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgeZero.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgeZero.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Rev64.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Rev64.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ushll.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ushll.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Rev16.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Rev16.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UsraVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsraVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlahElementScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqxtnVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqxtnVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrshrVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrshrVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SriScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SriScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
