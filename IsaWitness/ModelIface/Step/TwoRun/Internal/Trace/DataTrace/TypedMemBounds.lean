/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FlatDefs
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

variable [st : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {wr : Bool}

omit [IsaWitness.ModelIface.Step.StepFacts] st in
theorem size_bounds (h : SizeOK n) : 1 ≤ n ∧ n ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

include st in
theorem page_of_quantity (width : SizeOK n) (q : inQuantity16 va n) :
    va.toNat % 4096 + n ≤ 4096 := by
  obtain ⟨lo,hi⟩ := size_bounds width
  have h := st.inQuantity16_toNat q lo hi
  omega

include st in
theorem Access.of_quantity (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (dir : (if wr then acc.write else acc.read) = true) (width : SizeOK n)
    (q : inQuantity16 va n) : Access va n acc wr :=
  ⟨hel,rel,dir,width,page_of_quantity width q⟩

omit [IsaWitness.ModelIface.Step.StepFacts] st in
theorem Access.byte (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (dir : (if wr then acc.write else acc.read) = true) : Access va 1 acc wr :=
  ⟨hel,rel,dir,.inl rfl,by omega⟩

omit [IsaWitness.ModelIface.Step.StepFacts] st in
theorem pages_of_halves (width : SizeOK n) (align : va.toNat % n = 0) :
    va.toNat % 4096 + n ≤ 4096 ∧ (va + BitVec.ofNat 64 n).toNat % 4096 + n ≤ 4096 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases width with rfl | rfl | rfl | rfl | rfl <;> omega

omit [IsaWitness.ModelIface.Step.StepFacts] st in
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

omit [IsaWitness.ModelIface.Step.StepFacts] st in
theorem page_split_sat :
    ¬ ((4095#64).toNat % 4096 + 2 ≤ 4096) ∧
    (4095#64).toNat % 4096 + 1 ≤ 4096 ∧ (4096#64).toNat % 4096 + 1 ≤ 4096 := by decide

end IsaWitness.Std.Leak.TypedMem
