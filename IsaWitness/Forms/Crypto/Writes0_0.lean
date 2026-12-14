module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_writes.py; cycle-design S3 V2). -/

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

end
end IsaWitness.Forms.Impl
