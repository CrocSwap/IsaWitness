module
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Cssc.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Cssc.Umin.writes_ok :
    Forms.Cssc.Umin.data.AllProgs (·.Writes Forms.Cssc.Umin.data.writes) := by
  wk_walk

theorem Forms.Cssc.Smax.writes_ok :
    Forms.Cssc.Smax.data.AllProgs (·.Writes Forms.Cssc.Smax.data.writes) := by
  wk_walk

theorem Forms.Cssc.Smin.writes_ok :
    Forms.Cssc.Smin.data.AllProgs (·.Writes Forms.Cssc.Smin.data.writes) := by
  wk_walk

theorem Forms.Cssc.Abs.writes_ok :
    Forms.Cssc.Abs.data.AllProgs (·.Writes Forms.Cssc.Abs.data.writes) := by
  wk_walk

theorem Forms.Cssc.Cnt.writes_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.Writes Forms.Cssc.Cnt.data.writes) := by
  wk_walk

theorem Forms.Cssc.Ctz.writes_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.Writes Forms.Cssc.Ctz.data.writes) := by
  wk_walk

theorem Forms.Cssc.Umax.writes_ok :
    Forms.Cssc.Umax.data.AllProgs (·.Writes Forms.Cssc.Umax.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
