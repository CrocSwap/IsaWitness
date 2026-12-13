module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SqshlImmediateVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshlImmediateVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Ursqrte.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Ursqrte.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.ShsubVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.ShsubVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgeRegScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgeRegScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SuqaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SuqaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Xtn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Xtn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlslVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlslVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uaddw.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uaddw.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Usmmla.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Usmmla.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UhaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UhaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UshrVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UshrVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.NegScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.NegScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
