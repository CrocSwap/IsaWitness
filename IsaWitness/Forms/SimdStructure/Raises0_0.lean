module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St4LanePost.raiseKinds_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St4LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St1Lane.raiseKinds_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.St1Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St2MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St2MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St1MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.St1MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St3.raiseKinds_ok :
    Forms.SimdStructure.St3.data.AllProgs
      (·.Raises Forms.SimdStructure.St3.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.raiseKinds_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld4ReplicatePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.raiseKinds_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2ReplicatePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld2LanePost.raiseKinds_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3Lane.raiseKinds_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3Lane.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld2.raiseKinds_ok :
    Forms.SimdStructure.Ld2.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld2.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.St3Lane.raiseKinds_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.Raises Forms.SimdStructure.St3Lane.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
