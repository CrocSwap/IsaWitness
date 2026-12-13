module
public import IsaWitness.Forms.Crypto.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Crypto.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Crypto.SM3PARTW2.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3PARTW2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM4EKEY.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM4EKEY.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.AESMC.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.AESMC.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA256SU1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA256SU1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA256H.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA256H.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA1H.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1H.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA512H2.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA512H2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.XAR.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.XAR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.AESD.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.AESD.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3TT1B.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3TT1B.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3TT2B.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3TT2B.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA256SU0.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA256SU0.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
