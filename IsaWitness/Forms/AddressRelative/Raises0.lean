module
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.AddressRelative.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddressRelative.Adrp.raiseKinds_ok :
    Forms.AddressRelative.Adrp.data.AllProgs
      (·.Raises Forms.AddressRelative.Adrp.data.raiseKinds) := by
  rk_walk

theorem Forms.AddressRelative.Adrp.raises_ok :
    Forms.AddressRelative.Adrp.data.raises = false →
      Forms.AddressRelative.Adrp.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddressRelative.Adr.raiseKinds_ok :
    Forms.AddressRelative.Adr.data.AllProgs
      (·.Raises Forms.AddressRelative.Adr.data.raiseKinds) := by
  rk_walk

theorem Forms.AddressRelative.Adr.raises_ok :
    Forms.AddressRelative.Adr.data.raises = false →
      Forms.AddressRelative.Adr.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
