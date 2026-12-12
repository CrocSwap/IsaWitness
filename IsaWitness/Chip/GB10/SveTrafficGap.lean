/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultChainBound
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
private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem sum_subset (xs ys : List Nat) (unique : xs.Nodup) (sub : xs ⊆ ys) :
    xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp unique
    have eq := perm_sum (List.perm_cons_erase (sub (List.mem_cons_self ..)))
    rw [eq,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih _ nd
    intro y mem
    have diff : y ≠ x := fun e => outside (e ▸ mem)
    exact (List.mem_erase_of_ne diff).mpr (sub (List.mem_cons_of_mem _ mem))

theorem gb10_sve_traffic_gap {real : Type} [SailReal real]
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
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
      ∀ k, 0 < k → k < 16 → k ∉ counts → counts.sum ≤ 120 - k ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      observations.flatten.length ≤ 120 - k := by
  intro rows counts positive increasing k pos small missing
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  have sub : k :: counts ⊆ List.range' 1 15 := by
    intro i hi
    rw [List.mem_range'_1]
    rcases List.mem_cons.mp hi with rfl | h
    · exact ⟨pos,small⟩
    · exact ⟨positive i h,upper i h⟩
  have nd : (k :: counts).Nodup :=
    List.nodup_cons.mpr ⟨missing,increasing.imp fun h => Nat.ne_of_lt h⟩
  have cap := sum_subset _ _ nd sub
  rw [List.sum_cons,show (List.range' 1 15).sum = 120 by decide] at cap
  have total : counts.sum ≤ 120 - k := by omega
  refine ⟨total,?_⟩
  intro project observations
  have eq : observations.map List.length = counts :=
    (gb10_sve_fault_chain_bound attempts selected positive increasing).2 project |>.2
  rw [List.length_flatten,eq]
  exact total

end IsaWitness.Chip.GB10
end
