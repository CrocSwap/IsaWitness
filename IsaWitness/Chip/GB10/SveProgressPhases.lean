/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveFaultChainBound
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_progress_phases {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· ≤ ·) →
    ∃ kept : List (State × State),
      let ns := kept.map fun pair => (rows pair).length
      kept.Sublist attempts ∧ (∀ n, n ∈ ns ↔ n ∈ counts) ∧
      ns.Pairwise (· < ·) ∧ kept.length ≤ 15 := by
  intro rows counts pos mono
  let f := fun pair => (rows pair).length
  have compress (xs : List (State × State)) (ordered : (xs.map f).Pairwise (· ≤ ·)) :
      ∃ ys, List.Sublist ys xs ∧ (∀ n, n ∈ ys.map f ↔ n ∈ xs.map f) ∧
        (ys.map f).Pairwise (· < ·) := by
    induction xs with
    | nil => exact ⟨[],List.Sublist.refl _,fun _ => Iff.rfl,by simp⟩
    | cons a xs ih =>
      rw [List.map_cons,List.pairwise_cons] at ordered
      obtain ⟨ys,sub,mem,inc⟩ := ih ordered.2
      by_cases h : f a ∈ xs.map f
      · refine ⟨ys,sub.cons a,?_,inc⟩
        intro n
        rw [mem,List.map_cons,List.mem_cons]
        exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
      · refine ⟨a :: ys,sub.cons_cons a,?_,?_⟩
        · intro n
          simp only [List.map_cons,List.mem_cons,mem]
        · rw [List.map_cons,List.pairwise_cons]
          refine ⟨?_,inc⟩
          intro n hn
          have m := (mem n).mp hn
          exact Nat.lt_of_le_of_ne (ordered.1 n m) (fun e => h (e.symm ▸ m))
  obtain ⟨kept,sub,mem,inc⟩ := compress attempts mono
  refine ⟨kept,sub,mem,inc,?_⟩
  exact (gb10_sve_fault_chain_bound (real := real) kept (fun a h => selected a (sub.subset h))
    (fun n h => pos n ((mem n).mp h)) inc).1

end IsaWitness.Chip.GB10
end
