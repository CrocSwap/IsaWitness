/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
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
theorem gb10_sve_prefix_idempotent {real : Type} [SailReal real]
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
    ∀ before newMem m n,
      commit (commit before newMem m) newMem n = commit before newMem (max m n) ∧
      ∀ va, (false,va) ∈ bytes → commit (commit before newMem m) newMem n va = before va := by
  intro project accesses bytes commit before newMem m n
  have mono {a b : Nat} (le : a ≤ b) : bytes.take a ⊆ bytes.take b := by
    have sub := List.take_subset a (bytes.take b)
    rw [List.take_take,Nat.min_eq_left le] at sub
    exact sub
  have together : commit (commit before newMem m) newMem n = commit before newMem (max m n) := by
    funext va
    unfold commit
    rcases Nat.le_total m n with h | h
    · rw [Nat.max_eq_right h]
      by_cases mem : (true,va) ∈ bytes.take n
      · rw [ite_eq_left mem,ite_eq_left mem]
      · rw [ite_eq_right mem,ite_eq_right mem,ite_eq_right (fun hm => mem (mono h hm))]
    · rw [Nat.max_eq_left h]
      by_cases mem : (true,va) ∈ bytes.take n
      · rw [ite_eq_left mem,ite_eq_left (mono h mem)]
      · rw [ite_eq_right mem]
  refine ⟨together,?_⟩
  intro va read
  have safe := gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va read
  rw [together]
  exact ite_eq_right (fun mem => safe (List.take_subset _ bytes mem))

end IsaWitness.Chip.GB10
end
