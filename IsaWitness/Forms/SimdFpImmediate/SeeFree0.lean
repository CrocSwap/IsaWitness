module
public import IsaWitness.Forms.SimdFpImmediate.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdFpImmediate.Ldur.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.Ldur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpImmediate.StrPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.StrPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpImmediate.LdrPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.LdrPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpImmediate.LdrPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.LdrPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpImmediate.StrPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.StrPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpImmediate.Stur.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpImmediate.Stur.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
