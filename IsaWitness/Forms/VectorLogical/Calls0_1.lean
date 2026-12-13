module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.FmovImmediate.calls_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.Calls Forms.VectorLogical.FmovImmediate.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.FmovHalfImmediate.calls_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.Calls Forms.VectorLogical.FmovHalfImmediate.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.OrrImm.calls_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.Calls Forms.VectorLogical.OrrImm.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
