module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Conditional.CcmpReg.drawsSafe_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmnImm.drawsSafe_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csinv.drawsSafe_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csneg.drawsSafe_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csinc.drawsSafe_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csel.drawsSafe_ok :
    Forms.Conditional.Csel.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmpImm.drawsSafe_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmnReg.drawsSafe_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
