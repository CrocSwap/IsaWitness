module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adcs.drawsSafe_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Adc.drawsSafe_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Sbcs.drawsSafe_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Sbc.drawsSafe_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
