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
theorem gb10_sve_fault_chain_bound {real : Type} [SailReal real]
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
      attempts.length ≤ 15 ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      observations.length ≤ 15 ∧ observations.map List.length = counts := by
  intro rows counts positive increasing
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  have bound (ns : List Nat) (lo : Nat) (small : lo ≤ 16)
      (lower : ∀ n ∈ ns, lo ≤ n) (high : ∀ n ∈ ns, n < 16)
      (inc : ns.Pairwise (· < ·)) : ns.length + lo ≤ 16 := by
    induction ns generalizing lo with
    | nil => simpa
    | cons n ns ih =>
      obtain ⟨larger,tail⟩ := List.pairwise_cons.mp inc
      have l := lower n (by simp)
      have u := high n (by simp)
      have b := ih (n+1) u larger (fun m h => high m (List.mem_cons_of_mem _ h)) tail
      rw [List.length_cons]
      omega
  have len : attempts.length ≤ 15 := by
    have b := bound counts 1 (by decide) positive upper increasing
    unfold counts at b
    rw [List.length_map] at b
    omega
  refine ⟨len,?_⟩
  intro project observations
  refine ⟨by unfold observations; rwa [List.length_map],?_⟩
  unfold observations counts
  rw [List.map_map]
  apply List.map_congr_left
  intro pair h
  obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
  have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
    (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) 0).2.1
  exact (congrArg List.length eq).trans (List.length_map _)

end IsaWitness.Chip.GB10
end
