module
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Reversal.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Reversal.Rev32.calls_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.Calls Forms.Reversal.Rev32.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rev16.calls_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.Calls Forms.Reversal.Rev16.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rbit.calls_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.Calls Forms.Reversal.Rbit.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rev.calls_ok :
    Forms.Reversal.Rev.data.AllProgs (·.Calls Forms.Reversal.Rev.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
