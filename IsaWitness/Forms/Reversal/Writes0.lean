module
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Reversal.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Reversal.Rev32.writes_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.Writes Forms.Reversal.Rev32.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rev16.writes_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.Writes Forms.Reversal.Rev16.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rbit.writes_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.Writes Forms.Reversal.Rbit.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rev.writes_ok :
    Forms.Reversal.Rev.data.AllProgs (·.Writes Forms.Reversal.Rev.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
