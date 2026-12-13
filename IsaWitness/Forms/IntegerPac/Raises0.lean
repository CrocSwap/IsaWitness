module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.IntegerPac.Pacga.raiseKinds_ok :
    Forms.IntegerPac.Pacga.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacga.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacib.raiseKinds_ok :
    Forms.IntegerPac.Pacib.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacib.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Xpac.raiseKinds_ok :
    Forms.IntegerPac.Xpac.data.AllProgs
      (·.Raises Forms.IntegerPac.Xpac.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autia.raiseKinds_ok :
    Forms.IntegerPac.Autia.data.AllProgs
      (·.Raises Forms.IntegerPac.Autia.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacda.raiseKinds_ok :
    Forms.IntegerPac.Pacda.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacda.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autda.raiseKinds_ok :
    Forms.IntegerPac.Autda.data.AllProgs
      (·.Raises Forms.IntegerPac.Autda.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autdb.raiseKinds_ok :
    Forms.IntegerPac.Autdb.data.AllProgs
      (·.Raises Forms.IntegerPac.Autdb.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacia.raiseKinds_ok :
    Forms.IntegerPac.Pacia.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacia.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacdb.raiseKinds_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacdb.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autib.raiseKinds_ok :
    Forms.IntegerPac.Autib.data.AllProgs
      (·.Raises Forms.IntegerPac.Autib.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
