module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorPermute.Zip1.drawsSafe_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Trn2.drawsSafe_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Trn1.drawsSafe_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Uzp1.drawsSafe_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Zip2.drawsSafe_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Ext.drawsSafe_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Uzp2.drawsSafe_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
