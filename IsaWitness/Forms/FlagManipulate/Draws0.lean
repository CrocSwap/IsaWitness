module
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.FlagManipulate.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.FlagManipulate.Cfinv.drawsSafe_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Setf.drawsSafe_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Xaflag.drawsSafe_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Axflag.drawsSafe_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Rmif.drawsSafe_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
