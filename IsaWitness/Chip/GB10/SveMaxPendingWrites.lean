/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxPending
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveFullStart
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_max_pending_writes {real : Type} [SailReal real]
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
    ∀ before newMem k (changed : List (BitVec 64)), k < bytes.length →
      changed.Nodup → changed.length = 15 →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      (∀ a ∈ accesses, a.1 = true ∧ a.2.2 = 1) ∧
      (∀ va, (false,va) ∉ bytes) ∧
      ∃ start : BitVec 64, dataVATraceV3 (eventDelta s final) =
        (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,true)) := by
  intro project accesses bytes commit before newMem k changed strict unique count diff
  obtain ⟨_,len,store,_,_⟩ := gb10_sve_max_pending H matched host wb aligned view p hp hit ok
    project before newMem k changed strict unique count diff
  have unit := gb10_sve_store_only H matched host wb aligned view p hp hit ok store
  have shape : ∀ a ∈ accesses, a.1 = true ∧ a.2.2 = 1 := by
    intro a ha
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,rfl⟩ := unit row hr
    exact ⟨rfl,rfl⟩
  refine ⟨shape,?_,?_⟩
  · intro va read
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp read
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true ((Prod.mk.inj eq).1.symm.trans (shape a ha).1)
  · have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) k).2.1
    change bytes.length = 16 at len
    rw [flat,List.length_map] at len
    obtain ⟨start,wr,head,rows,_⟩ := gb10_sve_full_start H matched host wb aligned view p hp hit ok len
    obtain ⟨_,e⟩ := unit _ (List.mem_of_head? head)
    cases e
    exact ⟨start,rows⟩

end IsaWitness.Chip.GB10
end
