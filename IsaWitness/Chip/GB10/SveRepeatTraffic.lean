/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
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
private theorem split_sum (xs : List Nat) (k : Nat) :
    xs.sum = (xs.filter (fun i => i != k)).sum + k * xs.count k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases eq : a = k
    · subst a
      simp only [List.sum_cons,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,
        List.count_cons_self,Nat.mul_succ]
      omega
    · rw [List.count_cons_of_ne eq,List.filter_cons_of_pos (by simpa using eq),
          List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem budget (xs : List Nat) (r k : Nat)
    (upper : ∀ i ∈ xs, i < k) (cap : ∀ i, 0 < i → xs.count i ≤ r) :
    xs.sum ≤ (List.range k).sum * r := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons i is => exact False.elim (Nat.not_lt_zero i (upper i List.mem_cons_self))
  | succ k ih =>
    let ys := xs.filter (fun i => i != k)
    have lt : ∀ i ∈ ys, i < k := by
      intro i hi
      obtain ⟨mem,diff⟩ := List.mem_filter.mp hi
      have ne : i ≠ k := by simpa using diff
      have h := upper i mem
      omega
    have recBound := ih ys lt (fun i pos => Nat.le_trans (List.Sublist.count_le i List.filter_sublist) (cap i pos))
    have head : k * xs.count k ≤ k * r := by
      by_cases z : k = 0
      · simp [z]
      exact Nat.mul_le_mul_left _ (cap k (Nat.pos_of_ne_zero z))
    rw [split_sum xs k,List.range_succ,List.sum_append,List.sum_singleton,Nat.add_mul]
    exact Nat.add_le_add recBound head

theorem gb10_sve_repeat_traffic {real : Type} [SailReal real]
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
    ∀ r : Nat, (∀ n, 0 < n → counts.count n ≤ r) →
      counts.sum ≤ 120 * r ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      observations.flatten.length ≤ 120 * r ∧ observations.map List.length = counts := by
  intro rows counts r cap
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  have total := budget counts r 16 upper cap
  rw [show (List.range 16).sum = 120 by decide] at total
  refine ⟨total,?_⟩
  intro project observations
  have lengths : observations.map List.length = counts := by
    unfold observations counts
    rw [List.map_map]
    apply List.map_congr_left
    intro pair h
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) 0).2.1
    exact (congrArg List.length eq).trans (List.length_map _)
  rw [List.length_flatten,lengths]
  exact ⟨total,rfl⟩

end IsaWitness.Chip.GB10
end
