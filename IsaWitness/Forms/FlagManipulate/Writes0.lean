module
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.FlagManipulate.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.FlagManipulate.Cfinv.writes_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.Writes Forms.FlagManipulate.Cfinv.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Setf.writes_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.Writes Forms.FlagManipulate.Setf.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Xaflag.writes_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.Writes Forms.FlagManipulate.Xaflag.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Axflag.writes_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.Writes Forms.FlagManipulate.Axflag.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Rmif.writes_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.Writes Forms.FlagManipulate.Rmif.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
