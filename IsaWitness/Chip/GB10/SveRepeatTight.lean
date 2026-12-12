/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_repeat_tight {real : Type} [SailReal real]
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
    ∀ r : Nat, (∀ n : Nat, 0 < n → n ≤ 15 → counts.count n ≤ r) →
      (counts.filter (fun n => n != 0)).length = 15 * r →
      ∀ n, 0 < n → n ≤ 15 → counts.count n = r := by
  intro rows counts r cap saturated
  have upper (n) (mem : n ∈ counts) : n ≤ 15 := by
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact Nat.le_of_lt_succ ((gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above)
  let upto := fun k : Nat => counts.filter (fun n => decide (0 < n ∧ n ≤ k))
  have step (k : Nat) : (upto (k+1)).length = (upto k).length + counts.count (k+1) := by
    unfold upto
    suffices ∀ xs : List Nat,
        (xs.filter (fun n => decide (0 < n ∧ n ≤ k+1))).length =
        (xs.filter (fun n => decide (0 < n ∧ n ≤ k))).length + xs.count (k+1) from this counts
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp at ih
      by_cases e : x = k+1
      · subst x
        simp [ih] <;> omega
      · by_cases small : x ≤ k
        · have sm : x ≤ k+1 := by omega
          by_cases pos : 0 < x <;> simp [e,small,sm,pos] <;> omega
        · have big : ¬ x ≤ k+1 := by omega
          simp [e,small,big] <;> omega
  have bound (k : Nat) (le : k ≤ 15) : (upto k).length ≤ k * r := by
    induction k with
    | zero => simp [upto]; intros; omega
    | succ k ih =>
      rw [step,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (cap _ (by omega) le)
  have same : upto 15 = counts.filter (fun n => n != 0) := by
    apply List.filter_congr
    intro n mem
    by_cases eq : n = 0
    · simp [eq]
    · have pos : 0 < n := by omega
      simp [upper n mem,pos,eq]
  have tight (k : Nat) (le : k ≤ 15) (eq : (upto k).length = k * r) :
      ∀ n, 0 < n → n ≤ k → counts.count n = r := by
    induction k with
    | zero => intros; omega
    | succ k ih =>
      rw [step,Nat.succ_mul] at eq
      have prev := bound k (by omega)
      have last := cap (k+1) (by omega) le
      intro n pos hn
      rcases Nat.eq_or_lt_of_le hn with h | h
      · rw [h]; omega
      · exact ih (by omega) (by omega) n pos (by omega)
  exact tight 15 (by decide) (same ▸ saturated)

end IsaWitness.Chip.GB10
end
