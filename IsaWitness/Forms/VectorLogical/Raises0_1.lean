module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.FmovImmediate.raiseKinds_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.Raises Forms.VectorLogical.FmovImmediate.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.raiseKinds_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.Raises Forms.VectorLogical.FmovHalfImmediate.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.OrrImm.raiseKinds_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs
      (·.Raises Forms.VectorLogical.OrrImm.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
