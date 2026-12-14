module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.Crypto.SM3PARTW2.writes_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.Writes Forms.Crypto.SM3PARTW2.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM4EKEY.writes_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.Writes Forms.Crypto.SM4EKEY.data.writes) := by
  wk_walk

theorem Forms.Crypto.AESMC.writes_ok :
    Forms.Crypto.AESMC.data.AllProgs (·.Writes Forms.Crypto.AESMC.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA256SU1.writes_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.Writes Forms.Crypto.SHA256SU1.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA256H.writes_ok :
    Forms.Crypto.SHA256H.data.AllProgs (·.Writes Forms.Crypto.SHA256H.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA1H.writes_ok :
    Forms.Crypto.SHA1H.data.AllProgs (·.Writes Forms.Crypto.SHA1H.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA512H2.writes_ok :
    Forms.Crypto.SHA512H2.data.AllProgs (·.Writes Forms.Crypto.SHA512H2.data.writes) := by
  wk_walk

theorem Forms.Crypto.XAR.writes_ok :
    Forms.Crypto.XAR.data.AllProgs (·.Writes Forms.Crypto.XAR.data.writes) := by
  wk_walk

theorem Forms.Crypto.AESD.writes_ok :
    Forms.Crypto.AESD.data.AllProgs (·.Writes Forms.Crypto.AESD.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3TT1B.writes_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.Writes Forms.Crypto.SM3TT1B.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3TT2B.writes_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.Writes Forms.Crypto.SM3TT2B.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA256SU0.writes_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.Writes Forms.Crypto.SHA256SU0.data.writes) := by
  wk_walk


theorem Forms.Crypto.SHA512SU0.writes_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.Writes Forms.Crypto.SHA512SU0.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3SS1.writes_ok :
    Forms.Crypto.SM3SS1.data.AllProgs (·.Writes Forms.Crypto.SM3SS1.data.writes) := by
  wk_walk

theorem Forms.Crypto.AESE.writes_ok :
    Forms.Crypto.AESE.data.AllProgs (·.Writes Forms.Crypto.AESE.data.writes) := by
  wk_walk

theorem Forms.Crypto.AESIMC.writes_ok :
    Forms.Crypto.AESIMC.data.AllProgs (·.Writes Forms.Crypto.AESIMC.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA256H2.writes_ok :
    Forms.Crypto.SHA256H2.data.AllProgs (·.Writes Forms.Crypto.SHA256H2.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA1P.writes_ok :
    Forms.Crypto.SHA1P.data.AllProgs (·.Writes Forms.Crypto.SHA1P.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA512SU1.writes_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.Writes Forms.Crypto.SHA512SU1.data.writes) := by
  wk_walk

theorem Forms.Crypto.EOR3.writes_ok :
    Forms.Crypto.EOR3.data.AllProgs (·.Writes Forms.Crypto.EOR3.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3TT1A.writes_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.Writes Forms.Crypto.SM3TT1A.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA1SU0.writes_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.Writes Forms.Crypto.SHA1SU0.data.writes) := by
  wk_walk

theorem Forms.Crypto.BCAX.writes_ok :
    Forms.Crypto.BCAX.data.AllProgs (·.Writes Forms.Crypto.BCAX.data.writes) := by
  wk_walk

theorem Forms.Crypto.RAX1.writes_ok :
    Forms.Crypto.RAX1.data.AllProgs (·.Writes Forms.Crypto.RAX1.data.writes) := by
  wk_walk


theorem Forms.Crypto.SHA1M.writes_ok :
    Forms.Crypto.SHA1M.data.AllProgs (·.Writes Forms.Crypto.SHA1M.data.writes) := by
  wk_walk

theorem Forms.Crypto.PMULL.writes_ok :
    Forms.Crypto.PMULL.data.AllProgs (·.Writes Forms.Crypto.PMULL.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3TT2A.writes_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.Writes Forms.Crypto.SM3TT2A.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM4E.writes_ok :
    Forms.Crypto.SM4E.data.AllProgs (·.Writes Forms.Crypto.SM4E.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA512H.writes_ok :
    Forms.Crypto.SHA512H.data.AllProgs (·.Writes Forms.Crypto.SHA512H.data.writes) := by
  wk_walk

theorem Forms.Crypto.SM3PARTW1.writes_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.Writes Forms.Crypto.SM3PARTW1.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA1C.writes_ok :
    Forms.Crypto.SHA1C.data.AllProgs (·.Writes Forms.Crypto.SHA1C.data.writes) := by
  wk_walk

theorem Forms.Crypto.SHA1SU1.writes_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.Writes Forms.Crypto.SHA1SU1.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
