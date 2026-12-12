/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveExactFootprint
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

theorem gb10_sve_alias_loss {real : Type} [SailReal real]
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
    ∀ before newMem k (changed : List (BitVec 64)),
      ¬ ((bytes.take k).map Prod.snd).Nodup → changed.Nodup →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      changed.length < (bytes.take k).length ∧ changed.length ≤ k - 1 := by
  intro project accesses bytes commit before newMem k changed collision unique diff
  obtain ⟨_,touched⟩ := gb10_sve_cut_footprint H matched host wb aligned view p hp hit ok
    project before newMem k changed unique diff
  have incl : changed ⊆ (bytes.take k).map Prod.snd :=
    fun va hv => List.mem_map.mpr ⟨_,(touched va hv).1,rfl⟩
  have bound := unique.length_le_of_subset incl
  rw [List.length_map] at bound
  have ne : changed.length ≠ (bytes.take k).length :=
    fun eq => collision (gb10_sve_exact_footprint H matched host wb aligned view p hp hit ok
      project before newMem k changed unique eq diff).1
  have upper := List.length_take_le k bytes
  omega

end IsaWitness.Chip.GB10
end
