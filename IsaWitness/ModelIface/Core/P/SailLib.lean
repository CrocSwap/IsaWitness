module
public import IsaWitness.ModelIface.Core.Interface.SailEq
public section
/-! # IsaWitness.ModelIface.Core.P.SailLib (private): `SailLibLaws` holds. -/
namespace IsaWitness.ModelIface.Core.P

theorem join1_eq (xs : List (BitVec 1)) :
    Sail.BitVec.join1 xs =
      BitVec.ofNat xs.length (BitVec.ofBoolListBE (xs.map fun x => x[0])).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h := (BitVec.ofBoolListBE (xs.map fun x => x[0])).isLt
  simp only [List.length_map] at h
  simp only [Sail.BitVec.join1, BitVec.toNat_cast, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt h).symm

theorem sailLibLaws_holds : IsaWitness.ModelIface.SailEq.SailLibLaws where
  castWidth_eq x := Sail.BitVec.castWidth_eq x
  toNatChecked_of_nonneg n h := Sail.Int.toNatChecked_of_nonneg n h
  join1_eq := join1_eq

end IsaWitness.ModelIface.Core.P
