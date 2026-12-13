module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.calls_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.Calls Forms.SimdFpImmediate.Ldur.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.StrPre.calls_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.StrPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.LdrPre.calls_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.LdrPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.LdrPost.calls_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.LdrPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.StrPost.calls_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.StrPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.Stur.calls_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.Calls Forms.SimdFpImmediate.Stur.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
