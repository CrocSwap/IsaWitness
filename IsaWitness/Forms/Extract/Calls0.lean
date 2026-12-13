module
public import IsaWitness.Forms.Extract.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Extract.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Extract.Extr.calls_ok :
    Forms.Extract.Extr.data.AllProgs (·.Calls Forms.Extract.Extr.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
