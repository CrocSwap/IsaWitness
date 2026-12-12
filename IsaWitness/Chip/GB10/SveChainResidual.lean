/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultChainExact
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
theorem gb10_sve_chain_residual {real : Type} [SailReal real]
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
      let remaining := counts.map (fun n => 16 - n)
      remaining = (List.range' 1 15).reverse ∧ remaining.sum = 120 ∧ remaining.getLast? = some 1 ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      (observations.map List.length).map (fun n => 16 - n) = remaining := by
  intro rows counts positive increasing full remaining
  obtain ⟨exactCounts,lengths⟩ := gb10_sve_fault_chain_exact attempts selected positive increasing full
  change counts = List.range' 1 15 at exactCounts
  have same : remaining = (List.range' 1 15).map (fun n => 16 - n) := by
    unfold remaining
    rw [exactCounts]
  rw [same]
  refine ⟨by decide,by decide,by decide,?_⟩
  intro project observations
  exact congrArg (List.map (fun n => 16 - n)) (lengths project)

end IsaWitness.Chip.GB10
end
