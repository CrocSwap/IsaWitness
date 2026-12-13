module
public import IsaWitness.Forms.VectorLogical.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VectorLogical.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VectorLogical.FmovImmediate.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.FmovImmediate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.FmovHalfImmediate.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.FmovHalfImmediate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VectorLogical.OrrImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.VectorLogical.OrrImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
