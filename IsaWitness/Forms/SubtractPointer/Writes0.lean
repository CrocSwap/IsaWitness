module
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SubtractPointer.Subps.writes_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.Writes Forms.SubtractPointer.Subps.data.writes) := by
  wk_walk

theorem Forms.SubtractPointer.Subp.writes_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.Writes Forms.SubtractPointer.Subp.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
