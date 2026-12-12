/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveProbeVisible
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
theorem gb10_sve_loss_span {real : Type} [SailReal real]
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
    ∀ project : Option Nat → BitVec 64,
    let project₂ := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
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
      let after := fun payload => commit bytes₂ (commit bytes before payload m) peer n
      after low = after high →
      ∀ pos : bytes.take m ≠ [],
      ∃ head : Bool × BitVec 64, (bytes₂.take n).head? = some head ∧
        (((bytes.take m).getLast pos).2 - head.2).toNat ≤ 15 ∧
        ∀ b ∈ bytes.take m, (b.2 - head.2).toNat ≤ 15 := by
  intro store project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep after hidden pos
  have cover := (gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high sep).2.mp hidden
  have sub : bytes.take m ⊆ bytes₂.take n := by
    intro b hb
    have h := List.mem_of_mem_take hb
    have e : bytes = (dataVATraceV3 (eventDelta s final)).map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) m).2.1
    rw [e] at h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store r hr
    exact cover _ hb
  have dist : bytes₂.Pairwise (fun x y => (y.2 - x.2).toNat ≤ 15) := by
    have e : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun r => (r.2.2,project₂ r.1)) :=
      (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) n).2.1
    rw [e]
    apply List.pairwise_map.mpr
    exact (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).imp
      (fun d => d.2)
  have prefixDist := dist.sublist (List.take_prefix n bytes₂).sublist
  cases eq : bytes₂.take n with
  | nil =>
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ pos
    exact (List.ne_nil_of_mem (sub hb) eq).elim
  | cons head tail =>
    rw [eq] at prefixDist sub
    have bound (b) (hb : b ∈ bytes.take m) : (b.2 - head.2).toNat ≤ 15 := by
      rcases List.mem_cons.mp (sub hb) with rfl | h
      · simp
      exact (List.pairwise_cons.mp prefixDist).1 b h
    exact ⟨head,rfl,bound _ (List.getLast_mem pos),bound⟩

end IsaWitness.Chip.GB10
end
