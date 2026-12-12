/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCutDistance
public import IsaWitness.Chip.GB10.SveByteCut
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
theorem gb10_sve_cut_footprint {real : Type} [SailReal real]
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
    ∀ before newMem k (changed : List (BitVec 64)), changed.Nodup →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      changed.length ≤ min k 16 ∧
      ∀ va ∈ changed, (true,va) ∈ bytes.take k ∧ (false,va) ∉ bytes := by
  intro project accesses bytes commit before newMem k changed unique diff
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have writtenAt (va) (mem : va ∈ changed) : (true,va) ∈ bytes.take k := by
    apply Classical.byContradiction
    intro absent
    exact diff va mem (ite_eq_right absent)
  have sub : changed ⊆ (bytes.take k).map Prod.snd := by
    intro va mem
    exact List.mem_map.mpr ⟨_,writtenAt va mem,rfl⟩
  have len := unique.length_le_of_subset sub
  rw [List.length_map,List.length_take,flat,List.length_map] at len
  have bound := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  refine ⟨by omega,?_⟩
  have safe := gb10_sve_cut_distance H matched host wb aligned view p hp hit ok project
    before newMem k 0 changed unique
  have zero : commit before newMem 0 = before := by funext va; simp [commit]
  have noRead := (safe (fun va mem => by
    change commit before newMem k va ≠ commit before newMem 0 va
    rw [zero]
    exact diff va mem)).2
  exact fun va mem => ⟨writtenAt va mem,noRead va mem⟩

end IsaWitness.Chip.GB10
end
