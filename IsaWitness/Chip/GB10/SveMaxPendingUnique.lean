/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCutFootprint
public import IsaWitness.Chip.GB10.SveMaxPending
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

private theorem perm_of_cover {α : Type} [DecidableEq α] {xs ys : List α}
    (unique : xs.Nodup) (incl : xs ⊆ ys) (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => simp at size
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    have mem := incl (List.mem_cons_self ..)
    have perm := List.perm_cons_erase mem
    refine (List.Perm.cons x (ih distinct ?_ ?_)).trans perm.symm
    · intro a ha
      have full := perm.subset (incl (List.mem_cons_of_mem x ha))
      rcases List.mem_cons.mp full with eq | h
      · exact (fresh (eq ▸ ha)).elim
      exact h
    · rw [List.length_erase_of_mem mem]
      rw [List.length_cons] at size
      omega

theorem gb10_sve_max_pending_unique {real : Type} [SailReal real]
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
      k = 15 ∧ ((bytes.take 15).map Prod.snd).Nodup ∧
        changed.Perm ((bytes.take 15).map Prod.snd) ∧
        ∀ va ∈ changed, ((bytes.take 15).map Prod.snd).count va = 1 := by
  intro project accesses bytes commit before newMem k changed strict unique count diff
  obtain ⟨size,len,_⟩ := gb10_sve_max_pending H matched host wb aligned view p hp hit ok
    project before newMem k changed strict unique count diff
  obtain ⟨_,touched⟩ := gb10_sve_cut_footprint H matched host wb aligned view p hp hit ok
    project before newMem k changed unique diff
  subst k
  have incl : changed ⊆ (bytes.take 15).map Prod.snd := by
    intro va hv
    exact List.mem_map.mpr ⟨_,(touched va hv).1,rfl⟩
  have perm := perm_of_cover unique incl (by rw [count,List.length_map,List.length_take,len]; rfl)
  have pair := unique.perm perm
  exact ⟨rfl,pair,perm,fun va hv => pair.count_of_mem (incl hv)⟩

end IsaWitness.Chip.GB10
end
