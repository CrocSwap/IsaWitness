module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SqaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrsraVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrsraVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmullScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmullScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqaddScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqaddScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqnegVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqnegVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmlalVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmlalVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Cls.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Cls.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uaddl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uaddl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrshrScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrshrScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SrhaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SrhaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Smaxv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Smaxv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
