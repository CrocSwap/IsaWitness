module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemDefs
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {wr : Bool}

theorem size_bounds (h : SizeOK n) : 1 ≤ n ∧ n ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Apply to the individual quantity, even when the original instruction crosses a page. -/
theorem page_of_quantity (width : SizeOK n) (q : inQuantity16 va n) :
    va.toNat % 4096 + n ≤ 4096 := by
  obtain ⟨lo,hi⟩ := size_bounds width
  have h := inQuantity16_toNat q lo hi
  omega

theorem Access.of_quantity (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (dir : (if wr then acc.write else acc.read) = true) (width : SizeOK n)
    (q : inQuantity16 va n) : Access va n acc wr :=
  ⟨hel,rel,dir,width,page_of_quantity width q⟩

theorem Access.byte (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (dir : (if wr then acc.write else acc.read) = true) : Access va 1 acc wr :=
  ⟨hel,rel,dir,.inl rfl,by omega⟩

/-- Both halves fit, including a pair whose second half starts on the next page. -/
theorem pages_of_halves (width : SizeOK n) (align : va.toNat % n = 0) :
    va.toNat % 4096 + n ≤ 4096 ∧ (va + BitVec.ofNat 64 n).toNat % 4096 + n ≤ 4096 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases width with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The protected page is the one containing the first translated byte. -/
theorem Access.offMMIO (a : Access va n acc wr) {ad : AddressDescriptor}
    (offset : ad.paddress.address.toNat % 4096 = va.toNat % 4096)
    (first : Translate.isMMIO ad.paddress.address.toNat = false) : OffMMIO ad n := by
  have page := a.page
  have bound := ad.paddress.address.isLt
  refine ⟨by omega, fun i hi => ?_⟩
  have same : (ad.paddress.address.toNat + i) >>> 16 = ad.paddress.address.toNat >>> 16 := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  unfold Translate.isMMIO
  rw [same]
  exact first

/-- A two-byte aggregate can cross while both of its byte singles fit. -/
theorem page_split_sat :
    ¬ ((4095#64).toNat % 4096 + 2 ≤ 4096) ∧
    (4095#64).toNat % 4096 + 1 ≤ 4096 ∧ (4096#64).toNat % 4096 + 1 ≤ 4096 := by decide

theorem access_sat : ∃ acc, Access 4095#64 1 acc true ∧ ¬ Access 4095#64 1 acc false := by
  let acc : AccessDescriptor := { (default : AccessDescriptor) with
    acctype := .AccessType_GPR, el := EL0, ss := .SS_NonSecure, read := false, write := true,
    transactional := false, nonfault := false, firstfault := false, ls64 := false,
    tagaccess := false, a32lsmd := false }
  refine ⟨acc, Access.byte rfl ?_ rfl, fun bad => ?_⟩
  · exact ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : false = true := bad.direction
    cases eq

end
end IsaWitness.Std.Leak.TypedMem
