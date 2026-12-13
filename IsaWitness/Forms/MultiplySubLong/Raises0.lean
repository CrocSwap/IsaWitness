module
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.raiseKinds_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Raises Forms.MultiplySubLong.Umsubl.data.raiseKinds) := by
  rk_walk

theorem Forms.MultiplySubLong.Umsubl.raises_ok :
    Forms.MultiplySubLong.Umsubl.data.raises = false →
      Forms.MultiplySubLong.Umsubl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.MultiplySubLong.Smsubl.raiseKinds_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Raises Forms.MultiplySubLong.Smsubl.data.raiseKinds) := by
  rk_walk

theorem Forms.MultiplySubLong.Smsubl.raises_ok :
    Forms.MultiplySubLong.Smsubl.data.raises = false →
      Forms.MultiplySubLong.Smsubl.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
