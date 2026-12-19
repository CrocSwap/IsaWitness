/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicOldBytes
public import IsaWitness.Cycle.Export.UserAtomicStore

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint
  before_data okResult_some)
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
include hSP in

theorem storeBytes_get_inside {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (i : Nat) (hi : i < n) :
    (storeBytes M pa v).get? (pa + i) = some (v.extractLsb' (8 * i) 8) := by
  rw [Std.ExtHashMap.get?_eq_getElem?, hSP.storeBytes_eq_range]
  suffices ∀ k, i < k →
      ((List.range k).foldl (fun m j => m.insert (pa + j) (v.extractLsb' (8 * j) 8)) M)[pa + i]? =
        some (v.extractLsb' (8 * i) 8) from this n hi
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lt
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : k = i
    · subst k; simp
    · simpa [Std.ExtHashMap.getElem?_insert, h] using ih (by omega)


theorem add_ofNat_eq_iff {va q : BitVec 64} {i : Nat} (h : va.toNat + i < 2 ^ 64) :
    (va + BitVec.ofNat 64 i = q) ↔ q.toNat = va.toNat + i := by
  constructor
  · rintro rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt h]
  · intro hq
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hq, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt h]


end IsaWitness.Release.Instruction.Atomic
