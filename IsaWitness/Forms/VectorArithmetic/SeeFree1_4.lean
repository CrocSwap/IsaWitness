module
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table1` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SqrdmlshElementVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlshElementVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrshrunScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrshrunScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Smaxp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Smaxp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Shll.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Shll.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UrshlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UrshlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UqaddVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UqaddVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UshlScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UshlScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Uaddlp.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Uaddlp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Addv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Addv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Usubl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Usubl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Cmhs.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Cmhs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UabalVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UabalVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
