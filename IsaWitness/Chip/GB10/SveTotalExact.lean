/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTotalTraffic
public import IsaWitness.Chip.GB10.SveTrafficForcesFull
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000
theorem gb10_sve_total_exact {real : Type} [SailReal real]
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
        final.regs.PSTATE.EL ≠ EL0)
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
      let total := counts.sum + (dataVATraceV3 (eventDelta s final)).length
      total = 136 →
      attempts.length = 15 ∧
      (attempts ++ [(s,final)]).map (fun pair => (rows pair).length) = List.range' 1 16 ∧
      final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 ∧
      ∀ project : Option Nat → BitVec 64,
      let observations := (attempts ++ [(s,final)]).map fun pair =>
        ((rows pair).map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      observations.map List.length = List.range' 1 16 := by
  intro rows counts positive increasing total maxed
  obtain ⟨prior,last,user,pc⟩ := (gb10_sve_total_traffic attempts selected
    H matched host wb aligned view p hp hit ok positive increasing).2 maxed
  obtain ⟨size,exactCounts,obs⟩ :=
    gb10_sve_traffic_forces_full attempts selected positive increasing prior
  refine ⟨size,?_,user,pc,?_⟩
  · rw [List.map_append]
    change counts ++ [(dataVATraceV3 (eventDelta s final)).length] = _
    change counts = List.range' 1 15 at exactCounts
    rw [exactCounts,last]
    <;> rfl
  intro project observations
  have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
    (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) 0).2.1
  have len := congrArg List.length eq
  rw [List.length_map,last] at len
  unfold observations
  rw [List.map_append,List.map_append,obs project]
  simp only [List.map_cons,List.map_nil]
  exact congrArg (fun n => List.range' 1 15 ++ [n]) len

end IsaWitness.Chip.GB10
end
