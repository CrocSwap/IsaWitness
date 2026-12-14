module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.Crypto.SM3PARTW2.drawsSafe_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM4EKEY.drawsSafe_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.AESMC.drawsSafe_ok :
    Forms.Crypto.AESMC.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA256SU1.drawsSafe_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA256H.drawsSafe_ok :
    Forms.Crypto.SHA256H.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1H.drawsSafe_ok :
    Forms.Crypto.SHA1H.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA512H2.drawsSafe_ok :
    Forms.Crypto.SHA512H2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.XAR.drawsSafe_ok :
    Forms.Crypto.XAR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.AESD.drawsSafe_ok :
    Forms.Crypto.AESD.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3TT1B.drawsSafe_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3TT2B.drawsSafe_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA256SU0.drawsSafe_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA512SU0.drawsSafe_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3SS1.drawsSafe_ok :
    Forms.Crypto.SM3SS1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.AESE.drawsSafe_ok :
    Forms.Crypto.AESE.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.AESIMC.drawsSafe_ok :
    Forms.Crypto.AESIMC.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA256H2.drawsSafe_ok :
    Forms.Crypto.SHA256H2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1P.drawsSafe_ok :
    Forms.Crypto.SHA1P.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA512SU1.drawsSafe_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.EOR3.drawsSafe_ok :
    Forms.Crypto.EOR3.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3TT1A.drawsSafe_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1SU0.drawsSafe_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.BCAX.drawsSafe_ok :
    Forms.Crypto.BCAX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.RAX1.drawsSafe_ok :
    Forms.Crypto.RAX1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1M.drawsSafe_ok :
    Forms.Crypto.SHA1M.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.PMULL.drawsSafe_ok :
    Forms.Crypto.PMULL.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3TT2A.drawsSafe_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM4E.drawsSafe_ok :
    Forms.Crypto.SM4E.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA512H.drawsSafe_ok :
    Forms.Crypto.SHA512H.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SM3PARTW1.drawsSafe_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1C.drawsSafe_ok :
    Forms.Crypto.SHA1C.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crypto.SHA1SU1.drawsSafe_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
