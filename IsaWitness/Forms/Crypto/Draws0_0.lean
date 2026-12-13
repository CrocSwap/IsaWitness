module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_draws.py; cycle-design S3 V2). -/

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

end
end IsaWitness.Forms.Impl
