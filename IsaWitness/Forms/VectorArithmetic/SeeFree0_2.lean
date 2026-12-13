module
public import IsaWitness.Forms.VectorArithmetic.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorArithmetic.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorArithmetic.SliVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SliVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Subhn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Subhn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SabdVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SabdVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UminVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UminVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.Shrn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.Shrn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SmaxVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmaxVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmlahVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmlahVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqabsVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqabsVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SmlalElement.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SmlalElement.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqrdmulhScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqrdmulhScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.UabdlVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.UabdlVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorArithmetic.SqdmulhVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorArithmetic.SqdmulhVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
