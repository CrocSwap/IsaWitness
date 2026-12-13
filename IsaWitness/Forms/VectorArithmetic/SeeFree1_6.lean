module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.Uminv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uminv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Cmtst.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Cmtst.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqshlImmediateScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqshlImmediateScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SubVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SubVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.AbsScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.AbsScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uminp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uminp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshlImmediateVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshlImmediateVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UsraScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UsraScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmhiScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmhiScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.CmgtReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.CmgtReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
