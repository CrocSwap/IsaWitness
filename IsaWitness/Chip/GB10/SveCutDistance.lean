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
theorem gb10_sve_cut_distance {real : Type} [SailReal real]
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
    ∀ before newMem m n (changed : List (BitVec 64)), changed.Nodup →
      (∀ va ∈ changed, commit before newMem m va ≠ commit before newMem n va) →
      changed.length ≤ (n - m) + (m - n) ∧
      ∀ va ∈ changed, (false,va) ∉ bytes := by
  intro project accesses bytes commit before newMem m n changed unique diff
  have cover {a b : Nat} (le : a ≤ b)
      (ne : ∀ va ∈ changed, commit before newMem a va ≠ commit before newMem b va) :
      changed.length ≤ b - a ∧ ∀ va ∈ changed, (false,va) ∉ bytes := by
    have split := List.take_append_drop a (bytes.take b)
    rw [List.take_take,Nat.min_eq_left le] at split
    have mid (va) (hv : va ∈ changed) : (true,va) ∈ (bytes.take b).drop a := by
      apply Classical.byContradiction
      intro absent
      apply ne va hv
      unfold commit
      rw [← split]
      simp [absent]
    constructor
    · have sub : changed ⊆ ((bytes.take b).drop a).map Prod.snd := by
        intro va hv
        exact List.mem_map.mpr ⟨_,mid va hv,rfl⟩
      have bound := unique.length_le_of_subset sub
      rw [List.length_map,List.length_drop] at bound
      rw [List.length_take] at bound
      omega
    · intro va hv rd
      exact gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va rd
        (List.take_subset b bytes (List.drop_subset a _ (mid va hv)))
  rcases Nat.le_total m n with h | h
  · obtain ⟨bound,safe⟩ := cover h diff
    exact ⟨by omega,safe⟩
  · obtain ⟨bound,safe⟩ := cover h (fun va hv => Ne.symm (diff va hv))
    exact ⟨by omega,safe⟩

end IsaWitness.Chip.GB10
end
