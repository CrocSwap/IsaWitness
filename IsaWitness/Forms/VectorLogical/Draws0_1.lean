module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.FmovImmediate.drawsSafe_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.FmovHalfImmediate.drawsSafe_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorLogical.OrrImm.drawsSafe_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
