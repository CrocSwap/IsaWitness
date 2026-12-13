module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
