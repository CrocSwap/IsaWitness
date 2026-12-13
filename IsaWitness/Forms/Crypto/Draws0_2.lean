module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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
