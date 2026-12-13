module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adcs.writes_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.Writes Forms.AddSubCarry.Adcs.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Adc.writes_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.Writes Forms.AddSubCarry.Adc.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Sbcs.writes_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.Writes Forms.AddSubCarry.Sbcs.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Sbc.writes_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.Writes Forms.AddSubCarry.Sbc.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
