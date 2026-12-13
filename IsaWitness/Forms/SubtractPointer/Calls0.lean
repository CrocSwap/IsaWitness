module
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SubtractPointer.Subps.calls_ok :
    Forms.SubtractPointer.Subps.data.AllProgs (·.Calls Forms.SubtractPointer.Subps.data.calls) := by
  ck_walk

theorem Forms.SubtractPointer.Subp.calls_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.Calls Forms.SubtractPointer.Subp.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
