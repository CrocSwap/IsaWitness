/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCycleUnique
public import IsaWitness.Chip.GB10.SveByteEvents
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_next_uncommitted {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final)
    ∀ k : Nat, k < (rows.map (fun r => r.2.1)).sum →
      ((rows.take k).map (fun r => r.2.1)).sum = k ∧
      ∃ va : Nat, (rows.drop k).head? = some (some va,1,true) ∧
        some va ∉ (rows.take k).map Prod.fst ∧
        some va ∉ (rows.drop (k+1)).map Prod.fst ∧
        ∀ other, (rows.drop k).head? = some (some other,1,true) → other = va := by
  intro rows k strict
  have shape := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2
  have unitRows (xs : List (Option Nat × Nat × Bool)) (sub : xs ⊆ rows) :
      (xs.map (fun r => r.2.1)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨_,_,rfl,_⟩ := shape x (sub List.mem_cons_self)
      rw [List.map_cons,List.sum_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      exact Nat.add_comm _ _
  rw [unitRows rows (fun _ h => h)] at strict
  constructor
  · have len := unitRows _ (List.take_subset k rows)
    rw [List.length_take] at len
    omega
  obtain ⟨va,wr,eq,key⟩ := shape rows[k] (List.getElem_mem strict)
  have dir : wr = true := by
    cases wr
    · simp only [Bool.false_eq_true,if_false] at key
      rcases write with h | h <;> rw [h] at key <;> revert key <;> decide +kernel
    · rfl
  subst wr
  have unique : (rows.map Prod.fst).Nodup :=
    (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
  have splitRows : rows = rows.take k ++ (some va,1,true) :: rows.drop (k+1) := by
    rw [← eq,← List.drop_eq_getElem_cons strict,List.take_append_drop]
  rw [splitRows,List.map_append,List.map_cons] at unique
  have parts := List.pairwise_append.mp unique
  refine ⟨va,?_,fun h => parts.2.2 _ h _ List.mem_cons_self rfl,?_,?_⟩
  · rw [List.drop_eq_getElem_cons strict,eq,List.head?_cons]
  · exact (List.nodup_cons.mp parts.2.1).1
  intro other h
  rw [List.drop_eq_getElem_cons strict,eq,List.head?_cons] at h
  exact (Option.some.inj (Prod.mk.inj (Option.some.inj h)).1).symm

end IsaWitness.Chip.GB10
end
