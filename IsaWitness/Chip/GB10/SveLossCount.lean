/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeVisible
public import IsaWitness.Chip.GB10.SveFlatUnique
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveStoreNoRead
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
theorem gb10_sve_loss_count {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      let lost := fun va => prior low va ≠ prior high va ∧ after low va = after high va
      let common := ((bytes.take m).map Prod.snd).filter fun va => decide ((true,va) ∈ bytes₂.take n)
      common.Nodup ∧
        (∀ va, va ∈ common ↔ lost va) ∧
        ∀ changes : List (BitVec 64), changes.Nodup → (∀ va, va ∈ changes ↔ lost va) →
          changes.length = common.length := by
  intro store project accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep prior after lost common
  have unique : ((bytes.take m).map Prod.snd).Nodup :=
    ((gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).2 _ (List.take_prefix m bytes)).1
  have nd : common.Nodup := unique.filter _
  have typed (va) : va ∈ (bytes.take m).map Prod.snd ↔ (true,va) ∈ bytes.take m := by
    refine ⟨?_,fun mem => List.mem_map.mpr ⟨_,mem,rfl⟩⟩
    intro hv
    obtain ⟨⟨wr,a⟩,mem,rfl⟩ := List.mem_map.mp hv
    have all := List.mem_of_mem_take mem
    have flatEq : bytes = (dataVATraceV3 (eventDelta s final)).map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs k => xs.take k) (fun _ => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) m).2.1
    rw [flatEq] at all
    obtain ⟨r,hr,er⟩ := List.mem_map.mp all
    obtain ⟨_,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store r hr
    have dir : true = wr := (Prod.mk.inj er).1
    subst wr
    exact mem
  have spec (va) : va ∈ common ↔ lost va := by
    unfold common
    rw [List.mem_filter,decide_eq_true_eq,typed]
    by_cases l : (true,va) ∈ bytes.take m <;> by_cases r : (true,va) ∈ bytes₂.take n <;>
      simp [lost,after,prior,commit,l,r,sep va]
  refine ⟨nd,spec,?_⟩
  intro changes distinct same
  exact Nat.le_antisymm
    (distinct.length_le_of_subset (fun {va} h => (spec va).mpr ((same va).mp h)))
    (nd.length_le_of_subset (fun {va} h => (same va).mpr ((spec va).mp h)))

end IsaWitness.Chip.GB10
end
