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
theorem gb10_sve_chain_tail {real : Type} [SailReal real]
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
      attempts.length = 15 → counts.drop 13 = [14,15] ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := attempts.map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∃ a b, observations.drop 13 = [a,b] ∧ a.length = 14 ∧ b.length = 15 ∧
        16 - a.length = 2 ∧ 16 - b.length = 1 ∧
        (∀ k, 0 < k → k < a.length →
          k ≤ 13 ∧ k < b.length ∧ b.length - k = a.length - k + 1 ∧
          (a.drop k).length = 14 - k ∧ (b.drop k).length = 15 - k) ∧
          (∀ m, 0 < m → m < b.length → m ≤ 14 ∧ 0 < b.length - m ∧ b.length - m ≤ 14) := by
  intro rows counts positive increasing full
  obtain ⟨eq,all⟩ := gb10_sve_fault_chain_exact attempts selected positive increasing full
  refine ⟨by rw [show counts = List.range' 1 15 from eq]; rfl,?_⟩
  intro project observations
  have tail : (observations.drop 13).map List.length = [14,15] := by
    rw [List.map_drop,show observations.map List.length = List.range' 1 15 from all project]
    rfl
  generalize observations.drop 13 = last at *
  match last with
  | [] => contradiction
  | [_] => simp at tail
  | [a,b] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at tail
    refine ⟨a,b,rfl,tail.1,tail.2,by omega,by omega,?_⟩
    refine ⟨?_,fun m _ _ => by omega⟩
    intro k pos strict
    rw [List.length_drop,List.length_drop]
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  | _ :: _ :: _ :: _ => simp at tail

end IsaWitness.Chip.GB10
end
