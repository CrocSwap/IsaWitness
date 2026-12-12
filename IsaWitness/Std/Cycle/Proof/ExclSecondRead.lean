/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadErrorBase
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Kit.Translate.Internal.View
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Aligned exclusive accesses use the successful translation and its backing.
The update is applied before checking the bytes, including a possible AF update. -/
theorem exclSecondRead_ok {u : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Translate.Cfg} {pa : Nat} {upd : Option LeafUpdate} (args : ExclReadArgs u va 8 acc c)
    (aligned : IsAligned__1 va 8 = true)
    (ok : okResult (translate c (memOf u) (accessOf acc true) va) = some (pa, upd)) :
    ∃ w y, Mem_read va 8 acc u = .ok w y := by
  obtain ⟨scope, gpr, _, _, memory, little, width, backing⟩ := args
  have al : isAligned va 8 = true := by
    cases h : isAligned va 8
    · exact absurd (isAligned1_false va 8 width h) (by rw [show IsAligned__1 va (↑(8 : Nat)) = true from aligned]; decide)
    · rfl
  have q := inQuantity16_of_aligned width al
  specialize backing q
  rw [show IsAligned__1 va (↑(8 : Nat)) = true from aligned] at backing
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf u) (accessOf acc true) va nf with
    ⟨alt, a, attrs, ng, gp, one, success⟩ | faults
  · have hall : ∀ z ∈ (translate c (memOf u) (accessOf acc true) va).alts,
        ∃ p b g k, z.outcome = .ok p b g k ∧ (∀ i < 8, isMMIO (p + i) = false) ∧
          ∀ i < 8, ∃ v, (applyUpdate c.ee u.mem z.update).get? (p + i) = some v := by
      intro z hz
      have same : z = alt := List.mem_singleton.mp (one ▸ hz : z ∈ [alt])
      subst alt
      obtain ⟨ram, _, bytes⟩ := backing z hz a attrs ng gp success
      exact ⟨a, attrs, ng, gp, success, ram, bytes⟩
    obtain ⟨w, y, eq, _⟩ := memRead_run scope gpr memory width q al little hall
    exact ⟨w, y, eq⟩
  · have none := okResult_none_of (r := translate c (memOf u) (accessOf acc true) va) (by
      intro a ha p b g k
      obtain ⟨_, _, bad⟩ := faults a ha
      rw [bad]; simp)
    rw [none] at ok
    contradiction

end
end IsaWitness.Std.Cycle.Proof
