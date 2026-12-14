/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.Crypto.SM3PARTW2.census_writes_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM4EKEY.census_writes_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.AESMC.census_writes_ok :
    Forms.Crypto.AESMC.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA256SU1.census_writes_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA256H.census_writes_ok :
    Forms.Crypto.SHA256H.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA1H.census_writes_ok :
    Forms.Crypto.SHA1H.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA512H2.census_writes_ok :
    Forms.Crypto.SHA512H2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.XAR.census_writes_ok :
    Forms.Crypto.XAR.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.AESD.census_writes_ok :
    Forms.Crypto.AESD.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3TT1B.census_writes_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3TT2B.census_writes_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA256SU0.census_writes_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Crypto.SHA512SU0.census_writes_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3SS1.census_writes_ok :
    Forms.Crypto.SM3SS1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.AESE.census_writes_ok :
    Forms.Crypto.AESE.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.AESIMC.census_writes_ok :
    Forms.Crypto.AESIMC.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA256H2.census_writes_ok :
    Forms.Crypto.SHA256H2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA1P.census_writes_ok :
    Forms.Crypto.SHA1P.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA512SU1.census_writes_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.EOR3.census_writes_ok :
    Forms.Crypto.EOR3.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3TT1A.census_writes_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA1SU0.census_writes_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.BCAX.census_writes_ok :
    Forms.Crypto.BCAX.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.RAX1.census_writes_ok :
    Forms.Crypto.RAX1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Crypto.SHA1M.census_writes_ok :
    Forms.Crypto.SHA1M.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.PMULL.census_writes_ok :
    Forms.Crypto.PMULL.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3TT2A.census_writes_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM4E.census_writes_ok :
    Forms.Crypto.SM4E.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA512H.census_writes_ok :
    Forms.Crypto.SHA512H.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SM3PARTW1.census_writes_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA1C.census_writes_ok :
    Forms.Crypto.SHA1C.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crypto.SHA1SU1.census_writes_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
