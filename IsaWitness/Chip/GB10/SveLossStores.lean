/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeLoss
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
theorem gb10_sve_loss_stores {real : Type} [SailReal real]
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
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      lost ≠ [] → (p.key = st1bBrKey ∨ p.key = st1bBiKey) ∧
        (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden nonempty
  obtain ⟨va,hv⟩ := List.exists_mem_of_ne_nil lost nonempty
  obtain ⟨left,right⟩ := (gb10_sve_probe_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden).2.2 va hv
  constructor
  · have mem : (true,va) ∈ bytes := List.take_subset m bytes left
    have repr : bytes = (dataVATraceV3 (eventDelta s final)).map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs k => xs.take k) (fun k => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 0).2.1
    rw [repr] at mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    obtain ⟨a,wr,rfl,key⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 r hr
    have dir : wr = true := congrArg Prod.fst eq
    subst wr
    exact key
  · have mem : (true,va) ∈ bytes₂ := List.take_subset n bytes₂ right
    have repr : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun r => (r.2.2,project₂ r.1)) :=
      (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
        (fun xs k => xs.take k) (fun k => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 0).2.1
    rw [repr] at mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    obtain ⟨a,wr,rfl,key⟩ := (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 r hr
    have dir : wr = true := congrArg Prod.fst eq
    subst wr
    exact key

end IsaWitness.Chip.GB10
end
