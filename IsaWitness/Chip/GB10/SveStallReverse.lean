/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStallLast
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
theorem gb10_sve_stall_reverse {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before k (payloads : List (BitVec 64 → BitVec 8)),
      let replay := fun history : List (BitVec 64 → BitVec 8) =>
        history.foldl (fun mem value => commit mem value k) before
      replay payloads = replay payloads.reverse ↔
        ∀ first rest init last, payloads = first :: rest → payloads = init ++ [last] →
          ∀ va, (true,va) ∈ bytes.take k → first va = last va := by
  intro project accesses bytes commit before k payloads replay
  have endValue (init : List (BitVec 64 → BitVec 8)) last :
      replay (init ++ [last]) = commit before last k :=
    (gb10_sve_stall_last H matched host wb aligned view p hp hit ok project before k init last).1
  have frontValue (first : BitVec 64 → BitVec 8) rest :
      replay (first :: rest).reverse = commit before first k := by
    rw [List.reverse_cons,endValue]
  constructor
  · intro eq first rest init last headEq lastEq va wrote
    have f := frontValue first rest
    rw [← headEq,← eq,lastEq,endValue] at f
    simpa only [commit,ite_eq_left wrote] using congrFun f.symm va
  intro agree
  cases payloads with
  | nil => rfl
  | cons first rest =>
    obtain ⟨init,last,eq⟩ : ∃ init last, first :: rest = init ++ [last] := by
      cases h : (first :: rest).reverse with
      | nil =>
        have bad := congrArg List.reverse h
        simp only [List.reverse_reverse,List.reverse_nil] at bad
        contradiction
      | cons last tail =>
        refine ⟨tail.reverse,last,?_⟩
        have reversed := congrArg List.reverse h
        rw [List.reverse_reverse,List.reverse_cons] at reversed
        exact reversed
    rw [frontValue,eq,endValue]
    funext va
    by_cases h : (true,va) ∈ bytes.take k
    · simpa only [commit,ite_eq_left h] using (agree first rest init last rfl eq va h).symm
    · simp only [commit,ite_eq_right h]

end IsaWitness.Chip.GB10
end
