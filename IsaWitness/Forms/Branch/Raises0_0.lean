module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.B.raiseKinds_ok :
    Forms.Branch.B.data.AllProgs
      (·.Raises Forms.Branch.B.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.B.raises_ok :
    Forms.Branch.B.data.raises = false →
      Forms.Branch.B.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.ERETA.raiseKinds_ok :
    Forms.Branch.ERETA.data.AllProgs
      (·.Raises Forms.Branch.ERETA.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.RETA.raiseKinds_ok :
    Forms.Branch.RETA.data.AllProgs
      (·.Raises Forms.Branch.RETA.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BL.raiseKinds_ok :
    Forms.Branch.BL.data.AllProgs
      (·.Raises Forms.Branch.BL.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BL.raises_ok :
    Forms.Branch.BL.data.raises = false →
      Forms.Branch.BL.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.BLRA.raiseKinds_ok :
    Forms.Branch.BLRA.data.AllProgs
      (·.Raises Forms.Branch.BLRA.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.TBNZ.raiseKinds_ok :
    Forms.Branch.TBNZ.data.AllProgs
      (·.Raises Forms.Branch.TBNZ.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.TBNZ.raises_ok :
    Forms.Branch.TBNZ.data.raises = false →
      Forms.Branch.TBNZ.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.CBNZ.raiseKinds_ok :
    Forms.Branch.CBNZ.data.AllProgs
      (·.Raises Forms.Branch.CBNZ.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.CBNZ.raises_ok :
    Forms.Branch.CBNZ.data.raises = false →
      Forms.Branch.CBNZ.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.ERET.raiseKinds_ok :
    Forms.Branch.ERET.data.AllProgs
      (·.Raises Forms.Branch.ERET.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BR.raiseKinds_ok :
    Forms.Branch.BR.data.AllProgs
      (·.Raises Forms.Branch.BR.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BR.raises_ok :
    Forms.Branch.BR.data.raises = false →
      Forms.Branch.BR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.CBZ.raiseKinds_ok :
    Forms.Branch.CBZ.data.AllProgs
      (·.Raises Forms.Branch.CBZ.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.CBZ.raises_ok :
    Forms.Branch.CBZ.data.raises = false →
      Forms.Branch.CBZ.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.BCond.raiseKinds_ok :
    Forms.Branch.BCond.data.AllProgs
      (·.Raises Forms.Branch.BCond.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.BCond.raises_ok :
    Forms.Branch.BCond.data.raises = false →
      Forms.Branch.BCond.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Branch.RET.raiseKinds_ok :
    Forms.Branch.RET.data.AllProgs
      (·.Raises Forms.Branch.RET.data.raiseKinds) := by
  rk_walk

theorem Forms.Branch.RET.raises_ok :
    Forms.Branch.RET.data.raises = false →
      Forms.Branch.RET.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
