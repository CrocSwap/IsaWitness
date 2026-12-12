/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCycleUnique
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
theorem gb10_sve_suffix_agree {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    :
    ∀ project : Option Nat → BitVec 64,
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    (∀ a ∈ rows.map Prod.fst, ∀ b ∈ rows.map Prod.fst, project a = project b → a = b) →
    ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat),
      let commit := fun (n : Nat) (va : BitVec 64) =>
        if (true,va) ∈ bytes.take n then newMem va else before va
      commit k = commit bytes.length ↔
        ∀ va, (true,va) ∈ bytes.drop k → before va = newMem va := by
  intro project rows accesses bytes inj before newMem k commit
  have flat : bytes = rows.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have unique : (bytes.map Prod.snd).Nodup := by
    have raw := (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
    rw [flat,List.map_map]
    change (rows.map (project ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    apply List.pairwise_map.mpr
    refine raw.imp_of_mem ?_
    intro a b ha hb ne eq
    exact ne (inj a ha b hb eq)
  have partition : bytes.take k ++ bytes.drop k = bytes := List.take_append_drop k bytes
  have disjoint : ∀ va, (true,va) ∈ bytes.drop k → (true,va) ∉ bytes.take k := by
    have both : ((bytes.take k ++ bytes.drop k).map Prod.snd).Nodup := by rw [partition]; exact unique
    rw [List.map_append] at both
    intro va later earlier
    exact (List.pairwise_append.mp both).2.2 _ (List.mem_map.mpr ⟨_,earlier,rfl⟩)
      _ (List.mem_map.mpr ⟨_,later,rfl⟩) rfl
  unfold commit
  rw [List.take_length]
  constructor
  · intro same va later
    have all : (true,va) ∈ bytes := partition ▸ List.mem_append_right (bytes.take k) later
    have atVa := congrFun same va
    simpa only [if_neg (disjoint va later),if_pos all] using atVa
  intro agree
  funext va
  by_cases early : (true,va) ∈ bytes.take k
  · rw [if_pos early,if_pos (List.take_subset k bytes early)]
  rw [if_neg early]
  split
  next seen =>
    rw [← partition] at seen
    exact agree va ((List.mem_append.mp seen).resolve_left early)
  next => rfl

end IsaWitness.Chip.GB10
end
