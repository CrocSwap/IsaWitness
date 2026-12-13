module
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.writes_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Writes Forms.MultiplySubLong.Umsubl.data.writes) := by
  wk_walk

theorem Forms.MultiplySubLong.Smsubl.writes_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Writes Forms.MultiplySubLong.Smsubl.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
