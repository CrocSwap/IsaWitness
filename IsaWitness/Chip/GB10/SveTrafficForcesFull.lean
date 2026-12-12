/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveFaultChainExact
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_traffic_forces_full {real : Type} [SailReal real]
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
      counts.sum = 120 → attempts.length = 15 ∧  counts = List.range' 1 15 ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      observations.map List.length = List.range' 1 15 := by
  intro rows counts positive increasing total
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  have bound (ns : List Nat) (lo : Nat) (small : lo ≤ 16)
      (lower : ∀ n ∈ ns, lo ≤ n) (high : ∀ n ∈ ns, n < 16)
      (inc : ns.Pairwise (· < ·)) : 2 * ns.sum + (lo - 1) * (lo - 1) ≤ 225 + ns.length := by
    induction ns generalizing lo with
    | nil =>
      have h := Nat.mul_le_mul (show lo - 1 ≤ 15 by omega) (show lo - 1 ≤ 15 by omega)
      simp only [List.length_nil,List.sum_nil,Nat.mul_zero,Nat.zero_add]
      omega
    | cons n ns ih =>
      obtain ⟨larger,tail⟩ := List.pairwise_cons.mp inc
      have l := lower n (by simp)
      have u := high n (by simp)
      have b := ih (n+1) u larger (fun m h => high m (List.mem_cons_of_mem _ h)) tail
      have mono := Nat.mul_le_mul (Nat.sub_le_sub_right l 1) (Nat.sub_le_sub_right l 1)
      have gap : (n - 1) * (n - 1) + 2 * n ≤ n * n + 1 := by
        cases n with
        | zero => decide
        | succ k => simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]; omega
      rw [Nat.add_sub_cancel] at b
      rw [List.sum_cons,List.length_cons]
      omega
  have b := bound counts 1 (by decide) positive upper increasing
  have eq : counts.length = attempts.length := by unfold counts; rw [List.length_map]
  have cap := (gb10_sve_fault_chain_bound attempts selected positive increasing).1
  have full : attempts.length = 15 := by omega
  exact ⟨full,gb10_sve_fault_chain_exact attempts selected positive increasing full⟩

end IsaWitness.Chip.GB10
end
