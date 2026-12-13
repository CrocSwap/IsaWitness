module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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
