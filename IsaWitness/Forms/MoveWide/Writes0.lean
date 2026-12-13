module
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.MoveWide.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MoveWide.Movz.writes_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.Writes Forms.MoveWide.Movz.data.writes) := by
  wk_walk

theorem Forms.MoveWide.Movk.writes_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.Writes Forms.MoveWide.Movk.data.writes) := by
  wk_walk

theorem Forms.MoveWide.Movn.writes_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.Writes Forms.MoveWide.Movn.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
