module
public import IsaWitness.Forms.VectorLogical.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorLogical.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorLogical.BicImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.BicImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Movi.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Movi.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Bsl.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Bsl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Not.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Not.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Eor.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Eor.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Mvni.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Mvni.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.BicReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.BicReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Orn.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Orn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Bif.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Bif.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.Bit.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.Bit.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.OrrReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.OrrReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.And.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.And.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
