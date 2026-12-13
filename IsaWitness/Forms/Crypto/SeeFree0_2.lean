module
public import IsaWitness.Forms.Crypto.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Crypto.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Crypto.SHA1M.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1M.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.PMULL.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.PMULL.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3TT2A.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3TT2A.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM4E.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM4E.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA512H.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA512H.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3PARTW1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3PARTW1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA1C.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1C.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA1SU1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1SU1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
