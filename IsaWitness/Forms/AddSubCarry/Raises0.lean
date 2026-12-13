module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adcs.raiseKinds_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs
      (·.Raises Forms.AddSubCarry.Adcs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Adcs.raises_ok :
    Forms.AddSubCarry.Adcs.data.raises = false →
      Forms.AddSubCarry.Adcs.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Adc.raiseKinds_ok :
    Forms.AddSubCarry.Adc.data.AllProgs
      (·.Raises Forms.AddSubCarry.Adc.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Adc.raises_ok :
    Forms.AddSubCarry.Adc.data.raises = false →
      Forms.AddSubCarry.Adc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Sbcs.raiseKinds_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs
      (·.Raises Forms.AddSubCarry.Sbcs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Sbcs.raises_ok :
    Forms.AddSubCarry.Sbcs.data.raises = false →
      Forms.AddSubCarry.Sbcs.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Sbc.raiseKinds_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs
      (·.Raises Forms.AddSubCarry.Sbc.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Sbc.raises_ok :
    Forms.AddSubCarry.Sbc.data.raises = false →
      Forms.AddSubCarry.Sbc.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
