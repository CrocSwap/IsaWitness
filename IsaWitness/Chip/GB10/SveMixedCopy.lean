/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveReadPrefixMem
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
theorem gb10_sve_mixed_copy {real : Type} [SailReal real]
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
    (p₂.key = ld1bBrKey ∨ p₂.key = ld1bBiKey) →
    ∀ project project₂ : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project₂ row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ m n,
      ((∀ before newMem, commit bytes before newMem m = commit bytes₂ before newMem n) ↔
        ∀ va, (true,va) ∉ bytes.take m) ∧
      ((∀ va, (true,va) ∉ bytes.take m) ↔ bytes.take m = []) := by
  intro store load project project₂ accesses accesses₂ flat bytes bytes₂ commit m n
  have idle (before newMem : BitVec 64 → BitVec 8) : commit bytes₂ before newMem n = before :=
    gb10_sve_read_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ load project₂ n
      _ before newMem
  constructor
  · constructor
    · intro same va mem
      have eq := congrFun ((same (fun _ => 0) (fun _ => 1)).trans (idle _ _)) va
      simp [commit,mem] at eq
    · intro none before newMem
      rw [idle]
      funext va
      exact ite_eq_right (none va)
  · constructor
    · intro none
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have mem : a ∈ bytes := List.mem_of_mem_take ha
      have eq : bytes = (dataVATraceV3 (eventDelta s final)).map fun row => (row.2.2,project row.1) :=
        (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
          (fun xs k => xs.take k) (fun k => by simp) (fun _ _ _ => rfl)
          (fun _ _ _ _ => rfl) m).2.1
      rw [eq] at mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store r hr
      exact none _ ha
    · intro empty
      simp [empty]

end IsaWitness.Chip.GB10
end
