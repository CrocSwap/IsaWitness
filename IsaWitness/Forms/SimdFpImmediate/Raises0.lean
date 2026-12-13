module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.raiseKinds_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.Ldur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.StrPre.raiseKinds_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.StrPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.LdrPre.raiseKinds_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.LdrPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.LdrPost.raiseKinds_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.LdrPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.StrPost.raiseKinds_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.StrPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.Stur.raiseKinds_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.Stur.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
