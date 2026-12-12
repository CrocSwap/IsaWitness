/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCutDistance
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
theorem gb10_sve_peer_distance {real : Type} [SailReal real]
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
    ∀ before peer retry m n k (changed : List (BitVec 64)), changed.Nodup →
      (∀ va ∈ changed,
        commit bytes₂ (commit bytes before peer m) retry k va ≠
        commit bytes₂ (commit bytes before peer n) retry k va) →
      changed.length ≤ (n - m) + (m - n) ∧
      (bytes₂.drop k).length ≤ 16 - k ∧
      ∀ va ∈ changed, (false,va) ∉ bytes ∧ (true,va) ∉ bytes₂.take k := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit before peer retry m n k
    changed unique diff
  have missed (va) (hv : va ∈ changed) : (true,va) ∉ bytes₂.take k := by
    intro hitVA
    apply diff va hv
    unfold commit
    rw [ite_eq_left hitVA,ite_eq_left hitVA]
  have prior (va) (hv : va ∈ changed) :
      commit bytes before peer m va ≠ commit bytes before peer n va := by
    have h := diff va hv
    unfold commit at h
    rw [ite_eq_right (missed va hv),ite_eq_right (missed va hv)] at h
    exact h
  obtain ⟨bound,safe⟩ := gb10_sve_cut_distance H matched host wb aligned view p hp hit ok
    project before peer m n changed unique prior
  have flat₂ : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun row => (row.2.2,project₂ row.1)) :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have rest : (bytes₂.drop k).length ≤ 16 - k := by
    rw [List.length_drop,flat₂,List.length_map]
    exact Nat.sub_le_sub_right (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).1 k
  exact ⟨bound,rest,fun va hv => ⟨safe va hv,missed va hv⟩⟩

end IsaWitness.Chip.GB10
end
