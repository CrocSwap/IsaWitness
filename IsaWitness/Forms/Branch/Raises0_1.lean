module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.TBZ.raiseKinds_ok :
    Forms.Branch.TBZ.data.AllProgs
      (·.Raises Forms.Branch.TBZ.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.TBZ.raises_ok :
    Forms.Branch.TBZ.data.raises = false →
      Forms.Branch.TBZ.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.GCSB.raiseKinds_ok :
    Forms.Branch.GCSB.data.AllProgs
      (·.Raises Forms.Branch.GCSB.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BRA.raiseKinds_ok :
    Forms.Branch.BRA.data.AllProgs
      (·.Raises Forms.Branch.BRA.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BTI.raiseKinds_ok :
    Forms.Branch.BTI.data.AllProgs
      (·.Raises Forms.Branch.BTI.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BTI.raises_ok :
    Forms.Branch.BTI.data.raises = false →
      Forms.Branch.BTI.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.BCCond.raiseKinds_ok :
    Forms.Branch.BCCond.data.AllProgs
      (·.Raises Forms.Branch.BCCond.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.DRPS.raiseKinds_ok :
    Forms.Branch.DRPS.data.AllProgs
      (·.Raises Forms.Branch.DRPS.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BLR.raiseKinds_ok :
    Forms.Branch.BLR.data.AllProgs
      (·.Raises Forms.Branch.BLR.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BLR.raises_ok :
    Forms.Branch.BLR.data.raises = false →
      Forms.Branch.BLR.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
