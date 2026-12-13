module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorTransfer.InsGeneral.drawsSafe_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Umov.drawsSafe_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Tbl.drawsSafe_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Smov.drawsSafe_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.InsVector.drawsSafe_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupGeneral.drawsSafe_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupScalar.drawsSafe_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Tbx.drawsSafe_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupVector.drawsSafe_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
