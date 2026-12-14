module
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.calls_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.Calls Forms.SimdFpOrdered.Stlur.data.calls) := by
  ck_walk

theorem Forms.SimdFpOrdered.Ldapur.calls_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.Calls Forms.SimdFpOrdered.Ldapur.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
