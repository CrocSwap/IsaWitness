/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveHistoryMask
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
theorem gb10_sve_history_loss {real : Type} [SailReal real]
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
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m : Nat) (before low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      ∀ history : List (List (Bool × BitVec 64) × Nat × (BitVec 64 → BitVec 8)),
      let step := fun mem (peer : List (Bool × BitVec 64) × Nat × (BitVec 64 → BitVec 8)) => commit peer.1 mem peer.2.2 peer.2.1
      let after := fun payload => history.foldl step (commit bytes before payload m)
      ∀ hidden : List (BitVec 64), hidden.Nodup →
      (∀ va ∈ hidden, commit bytes before low m va ≠ commit bytes before high m va ∧
        after low va = after high va) →
      hidden.length ≤ (history.map fun peer => min peer.2.1 peer.1.length).sum := by
  intro project accesses bytes commit m before low high sep history step after hidden unique lost
  have mask := (gb10_sve_history_mask H matched host wb aligned view p hp hit ok
    project m before low high sep history).2
  let segments := history.map fun peer => peer.1.take peer.2.1
  have incl : hidden ⊆ segments.flatten.map Prod.snd := by
    intro va h
    obtain ⟨different,same⟩ := lost va h
    have written : (true,va) ∈ bytes.take m := by
      apply Classical.byContradiction
      intro miss
      exact different (by simp [commit,miss])
    obtain ⟨peer,hp,hit⟩ := (mask va written).mp same
    exact List.mem_map.mpr ⟨(true,va),List.mem_flatten.mpr
      ⟨_,List.mem_map.mpr ⟨peer,hp,rfl⟩,hit⟩,rfl⟩
  have bound := unique.length_le_of_subset incl
  rw [List.length_map,List.length_flatten] at bound
  have lengths : segments.map List.length = history.map fun peer => min peer.2.1 peer.1.length := by
    unfold segments
    rw [List.map_map]
    exact List.map_congr_left (fun _ _ => List.length_take)
  rw [lengths] at bound
  exact bound

end IsaWitness.Chip.GB10
end
