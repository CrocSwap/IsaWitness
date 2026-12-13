module
public import IsaWitness.Forms.VectorPermute.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorPermute.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorPermute.Zip1.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Zip1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Trn2.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Trn2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Trn1.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Trn1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Uzp1.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Uzp1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Zip2.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Zip2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Ext.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Ext.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorPermute.Uzp2.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorPermute.Uzp2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
