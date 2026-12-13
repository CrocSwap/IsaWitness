module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.FmovImmediate.writes_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.Writes Forms.VectorLogical.FmovImmediate.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.writes_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.Writes Forms.VectorLogical.FmovHalfImmediate.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.OrrImm.writes_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.Writes Forms.VectorLogical.OrrImm.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
