module
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.calls_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Calls Forms.MultiplySubLong.Umsubl.data.calls) := by
  ck_walk

theorem Forms.MultiplySubLong.Smsubl.calls_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Calls Forms.MultiplySubLong.Smsubl.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
