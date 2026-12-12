/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeVisible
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
theorem gb10_sve_probe_loss {real : Type} [SailReal real]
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
      lost.length ≤ min m (dataVATraceV3 (eventDelta s final)).length ∧
      lost.length ≤ min n (dataVATraceV3 (eventDelta s₂ final₂)).length ∧
      ∀ va ∈ lost, (true,va) ∈ bytes.take m ∧ (true,va) ∈ bytes₂.take n := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden
  have info := (gb10_sve_dual_footprint H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high sep).1
  have vis := (gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high sep).1
  have both (va) (hv : va ∈ lost) : (true,va) ∈ bytes.take m ∧ (true,va) ∈ bytes₂.take n := by
    have seen : (true,va) ∈ bytes.take m := (info va).1.mp (hidden va hv).1
    exact ⟨seen,Classical.byContradiction fun no => (vis va).mpr ⟨seen,no⟩ (hidden va hv).2⟩
  have bound (xs : List (Bool × BitVec 64)) (k : Nat) (sub : ∀ va ∈ lost, (true,va) ∈ xs.take k) :
      lost.length ≤ min k xs.length := by
    have incl : lost ⊆ (xs.take k).map Prod.snd := fun {_} h => List.mem_map.mpr ⟨_,sub _ h,rfl⟩
    simpa only [List.length_map,List.length_take] using unique.length_le_of_subset incl
  have len : bytes.length = (dataVATraceV3 (eventDelta s final)).length := by
    have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) m).2.1
    simpa only [List.length_map] using congrArg List.length eq
  have len₂ : bytes₂.length = (dataVATraceV3 (eventDelta s₂ final₂)).length := by
    have eq := (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) n).2.1
    simpa only [List.length_map] using congrArg List.length eq
  rw [← len,← len₂]
  exact ⟨bound bytes m (fun va h => (both va h).1),bound bytes₂ n (fun va h => (both va h).2),both⟩

end IsaWitness.Chip.GB10
end
