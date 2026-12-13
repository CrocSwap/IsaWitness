module
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.writes_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.Writes Forms.SimdFpOrdered.Stlur.data.writes) := by
  wk_walk

theorem Forms.SimdFpOrdered.Ldapur.writes_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.Writes Forms.SimdFpOrdered.Ldapur.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
