module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Translate

set_option autoImplicit false

-- CORE: both presentations extract the same byte for each of the eight legal AttrIndx values.
theorem mair_byte_run (i : Int) (hlo : 0 ≤ i) (hhi : i < 8) (mair2 mair : BitVec 64) (s : State) :
    AArch64_MAIRAttr i mair2 mair s = .ok (mairByte mair i.toNat) s := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mair_ok : StMAIR := by
  intro _ _ _ _ _ w _ i hlo hhi
  exact ⟨mairByte w.mair i.toNat, fun t _ => mair_byte_run i hlo hhi w.mair2 w.mair t, rfl⟩


end IsaWitness.Std.Translate.Proof
