module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld1LanePost.raiseKinds_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1LanePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3.raiseKinds_ok :
    Forms.SimdStructure.Ld3.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld1MultiplePost.raiseKinds_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld1MultiplePost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdStructure.Ld3LanePost.raiseKinds_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Raises Forms.SimdStructure.Ld3LanePost.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
