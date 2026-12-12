/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultChainExact
public import IsaWitness.Chip.GB10.SvePendingCount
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
theorem gb10_sve_chain_pending_exact {real : Type} [SailReal real]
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
    attempts.length = 15 →
    ∀ (project : Option Nat → BitVec 64)
      (cut : List (Bool × BitVec 64 × Nat) → Nat → List (Bool × BitVec 64 × Nat)),
    (∀ n, cut [] n = []) →
    (∀ wr va tail, cut ((wr,va,1) :: tail) 0 = []) →
    (∀ wr va tail n, cut ((wr,va,1) :: tail) (n+1) = (wr,va,1) :: cut tail n) →
      let obs := attempts.map fun pair =>
        let xs := (rows pair).map fun row => (row.2.2,project row.1,row.2.1)
        (List.range' 1 ((rows pair).length - 1)).map (cut xs)
      obs.map List.length = List.range' 0 15 ∧
      (obs.map List.length).sum = 105 ∧ ∀ ys ∈ obs, ys.Nodup := by
  intro rows counts positive increasing full project cut nil zero step obs
  have seq : counts = List.range' 1 15 :=
    (gb10_sve_fault_chain_exact (real := real) attempts selected positive increasing full).1
  have eq : obs.map List.length = counts.map (fun n => n - 1) := by
    unfold obs counts
    simp only [List.map_map,Function.comp_def,List.length_map,List.length_range']
  rw [eq,seq]
  refine ⟨by rfl,by rfl,?_⟩
  intro ys hy
  obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp hy
  obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair mem
  exact (gb10_sve_pending_count H matched host wb aligned view p hp hit ok project cut nil zero step).1

end IsaWitness.Chip.GB10
end
