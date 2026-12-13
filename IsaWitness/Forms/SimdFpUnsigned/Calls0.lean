module
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpUnsigned.Ldr.calls_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.Calls Forms.SimdFpUnsigned.Ldr.data.calls) := by
  ck_walk

theorem Forms.SimdFpUnsigned.Str.calls_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.Calls Forms.SimdFpUnsigned.Str.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
