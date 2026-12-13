module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld2Lane.raiseKinds_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4.raiseKinds_ok :
    Forms.SimdStructure.Ld4.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St1.raiseKinds_ok :
    Forms.SimdStructure.St1.data.AllProgs
      (·.Raises Forms.SimdStructure.St1.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4Lane.raiseKinds_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St2.raiseKinds_ok :
    Forms.SimdStructure.St2.data.AllProgs
      (·.Raises Forms.SimdStructure.St2.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St2Lane.raiseKinds_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.St2Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St3LanePost.raiseKinds_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St3LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St4.raiseKinds_ok :
    Forms.SimdStructure.St4.data.AllProgs
      (·.Raises Forms.SimdStructure.St4.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld1.raiseKinds_ok :
    Forms.SimdStructure.Ld1.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld2MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3Replicate.raiseKinds_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3Replicate.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
