module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.BicImm.drawsSafe_ok :
    Forms.VectorLogical.BicImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Movi.drawsSafe_ok :
    Forms.VectorLogical.Movi.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Bsl.drawsSafe_ok :
    Forms.VectorLogical.Bsl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Not.drawsSafe_ok :
    Forms.VectorLogical.Not.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Eor.drawsSafe_ok :
    Forms.VectorLogical.Eor.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Mvni.drawsSafe_ok :
    Forms.VectorLogical.Mvni.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.BicReg.drawsSafe_ok :
    Forms.VectorLogical.BicReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Orn.drawsSafe_ok :
    Forms.VectorLogical.Orn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Bif.drawsSafe_ok :
    Forms.VectorLogical.Bif.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.Bit.drawsSafe_ok :
    Forms.VectorLogical.Bit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.OrrReg.drawsSafe_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.And.drawsSafe_ok :
    Forms.VectorLogical.And.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
