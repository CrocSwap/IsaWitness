module
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdFpRegister.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpRegister.Ldr.calls_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.Calls Forms.SimdFpRegister.Ldr.data.calls) := by
  ck_walk

theorem Forms.SimdFpRegister.Str.calls_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.Calls Forms.SimdFpRegister.Str.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
