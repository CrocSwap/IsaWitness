/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStallLast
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
theorem gb10_sve_stall_distance {real : Type} [SailReal real]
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
    ∀ before k (left right : List (BitVec 64 → BitVec 8)) x y,
      let applyAll := fun payloads : List (BitVec 64 → BitVec 8) =>
        payloads.foldl (fun mem value => commit mem value k) before
      ∀ changed : List (BitVec 64), changed.Nodup →
        (∀ va ∈ changed, applyAll (left ++ [x]) va ≠ applyAll (right ++ [y]) va) →
        changed.length ≤ min k 16 ∧
        ∀ va ∈ changed, (true,va) ∈ bytes.take k ∧ x va ≠ y va := by
  intro project accesses bytes commit before k left right x y applyAll changed unique diff
  have fold := gb10_sve_stall_last H matched host wb aligned view p hp hit ok project before k
  have touch (va) (hv : va ∈ changed) : (true,va) ∈ bytes.take k ∧ x va ≠ y va := by
    have ne := diff va hv
    have l : applyAll (left ++ [x]) = commit before x k := (fold left x).1
    have r : applyAll (right ++ [y]) = commit before y k := (fold right y).1
    rw [l,r] at ne
    unfold commit at ne
    by_cases seen : (true,va) ∈ bytes.take k
    · exact ⟨seen,by simpa [seen] using ne⟩
    · simp [seen] at ne
  refine ⟨?_,touch⟩
  have sub : changed ⊆ (bytes.take k).map Prod.snd := by
    intro va hv
    exact List.mem_map.mpr ⟨_,(touch va hv).1,rfl⟩
  have bound := unique.length_le_of_subset sub
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  rw [List.length_map,List.length_take,flat,List.length_map] at bound
  have lim := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  omega

end IsaWitness.Chip.GB10
end
