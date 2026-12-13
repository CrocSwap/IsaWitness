module
public import IsaWitness.Forms.Crypto.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Crypto.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Crypto.SHA512SU0.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA512SU0.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3SS1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3SS1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.AESE.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.AESE.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.AESIMC.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.AESIMC.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA256H2.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA256H2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA1P.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1P.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA512SU1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA512SU1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.EOR3.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.EOR3.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SM3TT1A.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SM3TT1A.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.SHA1SU0.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.SHA1SU0.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.BCAX.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.BCAX.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Crypto.RAX1.raiseKinds_seeFree :
    ∀ k ∈ Forms.Crypto.RAX1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
