/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDeltaCopy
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
theorem gb10_sve_replay_covered {real : Type} [SailReal real]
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
    ∀ before newMem m (peer : BitVec 64 → BitVec 8),
      (∀ va, peer va ≠ commit before newMem m va → (true,va) ∈ bytes.drop m) →
      (fun va => if (true,va) ∈ bytes.drop m then newMem va else peer va) =
        commit before newMem bytes.length := by
  intro project accesses bytes commit before newMem m peer covered
  have le := Nat.min_le_right m bytes.length
  have extend : (fun va => if (true,va) ∈ (bytes.take bytes.length).drop (min m bytes.length)
      then newMem va else commit before newMem (min m bytes.length) va) =
      commit before newMem bytes.length :=
    (gb10_sve_delta_copy H matched host wb aligned view p hp hit ok project before newMem
      (min m bytes.length) bytes.length le).1
  have htake : bytes.take (min m bytes.length) = bytes.take m := by
    rw [← List.take_take,List.take_length]
  have hdrop : bytes.drop (min m bytes.length) = bytes.drop m := by
    rcases Nat.le_total m bytes.length with h | h
    · rw [Nat.min_eq_left h]
    rw [Nat.min_eq_right h,List.drop_length,List.drop_eq_nil_of_le h]
  rw [← extend]
  funext va
  by_cases mem : (true,va) ∈ bytes.drop m
  · simp [hdrop,mem]
  have stable : peer va = commit before newMem m va := Classical.byContradiction (fun diff => mem (covered va diff))
  simp [hdrop,mem,stable,commit,htake]

end IsaWitness.Chip.GB10
end
