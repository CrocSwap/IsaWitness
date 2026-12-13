module
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LeadingCount.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LeadingCount.Clz.raiseKinds_ok :
    Forms.LeadingCount.Clz.data.AllProgs
      (·.Raises Forms.LeadingCount.Clz.data.raiseKinds) := by
  rk_walk

theorem Forms.LeadingCount.Clz.raises_ok :
    Forms.LeadingCount.Clz.data.raises = false →
      Forms.LeadingCount.Clz.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LeadingCount.Cls.raiseKinds_ok :
    Forms.LeadingCount.Cls.data.AllProgs
      (·.Raises Forms.LeadingCount.Cls.data.raiseKinds) := by
  rk_walk

theorem Forms.LeadingCount.Cls.raises_ok :
    Forms.LeadingCount.Cls.data.raises = false →
      Forms.LeadingCount.Cls.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
