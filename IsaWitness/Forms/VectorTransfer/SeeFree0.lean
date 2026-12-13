module
public import IsaWitness.Forms.VectorTransfer.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorTransfer.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorTransfer.InsGeneral.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.InsGeneral.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.Umov.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.Umov.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.Tbl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.Tbl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.Smov.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.Smov.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.InsVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.InsVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.DupGeneral.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.DupGeneral.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.DupScalar.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.DupScalar.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.Tbx.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.Tbx.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorTransfer.DupVector.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorTransfer.DupVector.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
