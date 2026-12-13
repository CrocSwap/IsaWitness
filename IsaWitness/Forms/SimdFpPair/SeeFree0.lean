module
public import IsaWitness.Forms.SimdFpPair.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdFpPair.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdFpPair.StpPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.StpPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.LdpPost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.LdpPost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.LdpOffset.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.LdpOffset.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.StpPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.StpPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.LdpPre.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.LdpPre.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.Stnp.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.Stnp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.StpOffset.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.StpOffset.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdFpPair.Ldnp.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdFpPair.Ldnp.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
