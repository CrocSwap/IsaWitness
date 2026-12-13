module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
