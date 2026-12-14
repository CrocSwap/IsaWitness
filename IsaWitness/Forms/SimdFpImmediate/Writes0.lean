module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.writes_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.Writes Forms.SimdFpImmediate.Ldur.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.StrPre.writes_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.StrPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.LdrPre.writes_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.LdrPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.LdrPost.writes_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.LdrPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.StrPost.writes_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.StrPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.Stur.writes_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.Writes Forms.SimdFpImmediate.Stur.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
