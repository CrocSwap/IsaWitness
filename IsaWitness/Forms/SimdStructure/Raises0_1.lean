module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St2LanePost.raiseKinds_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St2LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.raiseKinds_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1ReplicatePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld1Replicate.raiseKinds_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1Replicate.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld1Lane.raiseKinds_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld2Replicate.raiseKinds_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2Replicate.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4LanePost.raiseKinds_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.raiseKinds_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3ReplicatePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4Replicate.raiseKinds_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4Replicate.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St4Lane.raiseKinds_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.St4Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St3MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St3MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St1LanePost.raiseKinds_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St1LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St4MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St4MultiplePost.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
