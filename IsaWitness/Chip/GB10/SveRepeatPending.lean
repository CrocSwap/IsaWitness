/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePendingCount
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
theorem gb10_sve_repeat_pending {real : Type} [SailReal real]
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
    ∀ project : Option Nat → BitVec 64,
    let pending := attempts.map fun pair =>
      let xs := (rows pair).map fun r => (r.2.2,project r.1,r.2.1)
      (List.range' 1 ((rows pair).length - 1)).map fun k => xs.take k
    (∀ obs ∈ pending, obs.Nodup) ∧
      pending.map List.length = counts.map (· - 1) ∧ pending.flatten.length ≤ 105 * r := by
  intro rows counts r cap project pending
  have sizes : ∀ pair ∈ attempts,
      let xs := (rows pair).map fun r => (r.2.2,project r.1,r.2.1)
      let obs := (List.range' 1 ((rows pair).length - 1)).map fun k => xs.take k
      obs.Nodup ∧ obs.length = (rows pair).length - 1 := by
    intro pair mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,_⟩ := selected pair mem
    obtain ⟨nd,len,_⟩ := gb10_sve_pending_count H matched host wb aligned view p hp hit ok
      project (fun xs n => xs.take n) (fun _ => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl)
    exact ⟨nd,len⟩
  have eq : pending.map List.length = counts.map (· - 1) := by
    unfold pending counts
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun pair h => (sizes pair h).2)
  refine ⟨?_,eq,?_⟩
  · intro obs h
    obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp h
    exact (sizes pair mem).1
  rw [List.length_flatten,eq]
  have upper (n) (mem : n ∈ counts) : n ≤ 15 := by
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact Nat.le_of_lt_succ ((gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above)
  let cost := fun (xs : List Nat) (k : Nat) =>
    (xs.map fun n => if n ≤ k then n - 1 else 0).sum
  have step (k : Nat) (xs : List Nat) :
      cost xs (k+1) = cost xs k + k * xs.count (k+1) := by
    induction xs with
    | nil => simp [cost]
    | cons n ns ih =>
      change (if n ≤ k+1 then n - 1 else 0) + cost ns (k+1) =
        (if n ≤ k then n - 1 else 0) + cost ns k + k * (n :: ns).count (k+1)
      rw [ih,List.count_cons]
      by_cases same : n = k+1
      · subst n
        simp [Nat.mul_add,show ¬ k+1 ≤ k by omega] <;> omega
      · by_cases le : n ≤ k
        · simp [same,le,show n ≤ k+1 by omega,Nat.add_assoc]
        · simp [same,le,show ¬ n ≤ k+1 by omega]
  have bound (k : Nat) (small : k ≤ 15) :
      cost counts k ≤ (List.range k).sum * r := by
    induction k with
    | zero =>
      have zero (xs : List Nat) : cost xs 0 = 0 := by
        induction xs with
        | nil => rfl
        | cons n ns ih =>
          change (if n ≤ 0 then n - 1 else 0) + cost ns 0 = 0
          rw [ih]
          split <;> omega
      simp [zero]
    | succ k ih =>
      rw [step,List.range_succ,List.sum_append,List.sum_singleton,Nat.add_mul]
      exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_left k (cap _ (by omega) small))
  have same : counts.map (· - 1) = counts.map (fun n => if n ≤ 15 then n - 1 else 0) :=
    List.map_congr_left (fun n h => by simp [upper n h])
  rw [same]
  exact bound 15 (by decide)

end IsaWitness.Chip.GB10
end
