module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Conditional.CcmpReg.writes_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.Writes Forms.Conditional.CcmpReg.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmnImm.writes_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.Writes Forms.Conditional.CcmnImm.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csinv.writes_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.Writes Forms.Conditional.Csinv.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csneg.writes_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.Writes Forms.Conditional.Csneg.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csinc.writes_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.Writes Forms.Conditional.Csinc.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csel.writes_ok :
    Forms.Conditional.Csel.data.AllProgs (·.Writes Forms.Conditional.Csel.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmpImm.writes_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.Writes Forms.Conditional.CcmpImm.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmnReg.writes_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.Writes Forms.Conditional.CcmnReg.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
