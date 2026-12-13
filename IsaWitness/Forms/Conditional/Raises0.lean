module
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Conditional.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Conditional.CcmpReg.raiseKinds_ok :
    Forms.Conditional.CcmpReg.data.AllProgs
      (·.Raises Forms.Conditional.CcmpReg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmpReg.raises_ok :
    Forms.Conditional.CcmpReg.data.raises = false →
      Forms.Conditional.CcmpReg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmnImm.raiseKinds_ok :
    Forms.Conditional.CcmnImm.data.AllProgs
      (·.Raises Forms.Conditional.CcmnImm.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmnImm.raises_ok :
    Forms.Conditional.CcmnImm.data.raises = false →
      Forms.Conditional.CcmnImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csinv.raiseKinds_ok :
    Forms.Conditional.Csinv.data.AllProgs
      (·.Raises Forms.Conditional.Csinv.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csinv.raises_ok :
    Forms.Conditional.Csinv.data.raises = false →
      Forms.Conditional.Csinv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csneg.raiseKinds_ok :
    Forms.Conditional.Csneg.data.AllProgs
      (·.Raises Forms.Conditional.Csneg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csneg.raises_ok :
    Forms.Conditional.Csneg.data.raises = false →
      Forms.Conditional.Csneg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csinc.raiseKinds_ok :
    Forms.Conditional.Csinc.data.AllProgs
      (·.Raises Forms.Conditional.Csinc.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csinc.raises_ok :
    Forms.Conditional.Csinc.data.raises = false →
      Forms.Conditional.Csinc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csel.raiseKinds_ok :
    Forms.Conditional.Csel.data.AllProgs
      (·.Raises Forms.Conditional.Csel.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csel.raises_ok :
    Forms.Conditional.Csel.data.raises = false →
      Forms.Conditional.Csel.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmpImm.raiseKinds_ok :
    Forms.Conditional.CcmpImm.data.AllProgs
      (·.Raises Forms.Conditional.CcmpImm.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmpImm.raises_ok :
    Forms.Conditional.CcmpImm.data.raises = false →
      Forms.Conditional.CcmpImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmnReg.raiseKinds_ok :
    Forms.Conditional.CcmnReg.data.AllProgs
      (·.Raises Forms.Conditional.CcmnReg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmnReg.raises_ok :
    Forms.Conditional.CcmnReg.data.raises = false →
      Forms.Conditional.CcmnReg.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
