module
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Sve.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

-- `ds_walk` needs more than the default heartbeats on this form.
set_option maxHeartbeats 1000000 in
theorem Forms.Sve.Cntd.drawsSafe_ok :
    Forms.Sve.Cntd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
