module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adcs.calls_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.Calls Forms.AddSubCarry.Adcs.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Adc.calls_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.Calls Forms.AddSubCarry.Adc.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Sbcs.calls_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.Calls Forms.AddSubCarry.Sbcs.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Sbc.calls_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.Calls Forms.AddSubCarry.Sbc.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
