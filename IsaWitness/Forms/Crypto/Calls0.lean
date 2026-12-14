module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.Crypto.SM3PARTW2.calls_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.Calls Forms.Crypto.SM3PARTW2.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM4EKEY.calls_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.Calls Forms.Crypto.SM4EKEY.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESMC.calls_ok :
    Forms.Crypto.AESMC.data.AllProgs (·.Calls Forms.Crypto.AESMC.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256SU1.calls_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.Calls Forms.Crypto.SHA256SU1.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256H.calls_ok :
    Forms.Crypto.SHA256H.data.AllProgs (·.Calls Forms.Crypto.SHA256H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1H.calls_ok :
    Forms.Crypto.SHA1H.data.AllProgs (·.Calls Forms.Crypto.SHA1H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512H2.calls_ok :
    Forms.Crypto.SHA512H2.data.AllProgs (·.Calls Forms.Crypto.SHA512H2.data.calls) := by
  ck_walk

theorem Forms.Crypto.XAR.calls_ok :
    Forms.Crypto.XAR.data.AllProgs (·.Calls Forms.Crypto.XAR.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESD.calls_ok :
    Forms.Crypto.AESD.data.AllProgs (·.Calls Forms.Crypto.AESD.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT1B.calls_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.Calls Forms.Crypto.SM3TT1B.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT2B.calls_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.Calls Forms.Crypto.SM3TT2B.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256SU0.calls_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.Calls Forms.Crypto.SHA256SU0.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512SU0.calls_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.Calls Forms.Crypto.SHA512SU0.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3SS1.calls_ok :
    Forms.Crypto.SM3SS1.data.AllProgs (·.Calls Forms.Crypto.SM3SS1.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESE.calls_ok :
    Forms.Crypto.AESE.data.AllProgs (·.Calls Forms.Crypto.AESE.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESIMC.calls_ok :
    Forms.Crypto.AESIMC.data.AllProgs (·.Calls Forms.Crypto.AESIMC.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256H2.calls_ok :
    Forms.Crypto.SHA256H2.data.AllProgs (·.Calls Forms.Crypto.SHA256H2.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1P.calls_ok :
    Forms.Crypto.SHA1P.data.AllProgs (·.Calls Forms.Crypto.SHA1P.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512SU1.calls_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.Calls Forms.Crypto.SHA512SU1.data.calls) := by
  ck_walk

theorem Forms.Crypto.EOR3.calls_ok :
    Forms.Crypto.EOR3.data.AllProgs (·.Calls Forms.Crypto.EOR3.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT1A.calls_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.Calls Forms.Crypto.SM3TT1A.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1SU0.calls_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.Calls Forms.Crypto.SHA1SU0.data.calls) := by
  ck_walk

theorem Forms.Crypto.BCAX.calls_ok :
    Forms.Crypto.BCAX.data.AllProgs (·.Calls Forms.Crypto.BCAX.data.calls) := by
  ck_walk

theorem Forms.Crypto.RAX1.calls_ok :
    Forms.Crypto.RAX1.data.AllProgs (·.Calls Forms.Crypto.RAX1.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1M.calls_ok :
    Forms.Crypto.SHA1M.data.AllProgs (·.Calls Forms.Crypto.SHA1M.data.calls) := by
  ck_walk

theorem Forms.Crypto.PMULL.calls_ok :
    Forms.Crypto.PMULL.data.AllProgs (·.Calls Forms.Crypto.PMULL.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT2A.calls_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.Calls Forms.Crypto.SM3TT2A.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM4E.calls_ok :
    Forms.Crypto.SM4E.data.AllProgs (·.Calls Forms.Crypto.SM4E.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512H.calls_ok :
    Forms.Crypto.SHA512H.data.AllProgs (·.Calls Forms.Crypto.SHA512H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3PARTW1.calls_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.Calls Forms.Crypto.SM3PARTW1.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1C.calls_ok :
    Forms.Crypto.SHA1C.data.AllProgs (·.Calls Forms.Crypto.SHA1C.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1SU1.calls_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.Calls Forms.Crypto.SHA1SU1.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
