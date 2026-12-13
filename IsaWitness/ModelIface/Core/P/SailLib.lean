module
public import IsaWitness.ModelIface.Core.Interface.SailEq
public section
/-! # IsaWitness.ModelIface.Core.P.SailLib (private): `SailLibLaws` holds. -/
namespace IsaWitness.ModelIface.Core.P

theorem sailLibLaws_holds : IsaWitness.ModelIface.SailEq.SailLibLaws where
  castWidth_eq x := Sail.BitVec.castWidth_eq x
  toNatChecked_of_nonneg n h := Sail.Int.toNatChecked_of_nonneg n h

end IsaWitness.ModelIface.Core.P
