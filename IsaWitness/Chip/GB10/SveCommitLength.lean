/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFlatUnique
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_commit_length {real : Type} [SailReal real]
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
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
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
    ∀ m n, (∀ old new, commit bytes old new m = commit bytes₂ old new n) →
      (∀ va, (true,va) ∈ bytes.take m ↔ (true,va) ∈ bytes₂.take n) ∧
      (bytes.take m).length = (bytes₂.take n).length := by
  intro store store₂ project accesses accesses₂ flat bytes bytes₂ commit m n same
  have sets (va : BitVec 64) : (true,va) ∈ bytes.take m ↔ (true,va) ∈ bytes₂.take n := by
    have eq := congrFun (same (fun _ => 0) (fun _ => 1)) va
    by_cases a : (true,va) ∈ bytes.take m <;> by_cases b : (true,va) ∈ bytes₂.take n <;>
      simp [commit,a,b] at eq ⊢
  have unique : ((bytes.take m).map Prod.snd).Nodup :=
    ((gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).2 _ (List.take_prefix m bytes)).1
  have spec (va : BitVec 64) :
      (true,va) ∈ bytes.take m ↔ va ∈ (bytes.take m).map Prod.snd := by
    let rows := dataVATraceV3 (eventDelta s final)
    have eq : bytes = rows.map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs l => xs.take l) (by intro l; simp) (by intros; rfl) (by intros; rfl) m).2.1
    have addr : (bytes.take m).map Prod.snd = (rows.take m).map (fun r => project r.1) := by
      rw [eq,← List.map_take,List.map_map]
      rfl
    rw [addr]
    exact (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok
      store project (fun _ => false) (fun _ => true) m va).1
  have unique₂ : ((bytes₂.take n).map Prod.snd).Nodup :=
    ((gb10_sve_flat_unique H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 _ (List.take_prefix n bytes₂)).1
  have spec₂ (va : BitVec 64) :
      (true,va) ∈ bytes₂.take n ↔ va ∈ (bytes₂.take n).map Prod.snd := by
    let rows := dataVATraceV3 (eventDelta s₂ final₂)
    have eq : bytes₂ = rows.map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project
        (fun xs l => xs.take l) (by intro l; simp) (by intros; rfl) (by intros; rfl) n).2.1
    have addr : (bytes₂.take n).map Prod.snd = (rows.take n).map (fun r => project r.1) := by
      rw [eq,← List.map_take,List.map_map]
      rfl
    rw [addr]
    exact (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      store₂ project (fun _ => false) (fun _ => true) n va).1
  have both (va) := (spec va).symm.trans ((sets va).trans (spec₂ va))
  have left := unique.length_le_of_subset (fun va h => (both va).mp h)
  have right := unique₂.length_le_of_subset (fun va h => (both va).mpr h)
  exact ⟨sets,by simpa only [List.length_map] using Nat.le_antisymm left right⟩

end IsaWitness.Chip.GB10
end
