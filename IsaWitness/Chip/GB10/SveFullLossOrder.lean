/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLossRetires
public import IsaWitness.Chip.GB10.SveCommitOrder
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
theorem gb10_sve_full_loss_order {real : Type} [SailReal real]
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
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      lost.length = 16 →
      bytes = bytes₂ ∧ accesses = accesses₂ := by
  intro project accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden size
  obtain ⟨left,right,full,full₂,_⟩ := gb10_sve_loss_retires H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project m n before peer low high
    sep lost unique hidden size
  obtain ⟨_,_,both⟩ := gb10_sve_probe_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project m n before peer low high
    sep lost unique hidden
  have cover (xs : List (Bool × BitVec 64)) (len : xs.length = 16)
      (sub : ∀ va ∈ lost, (true,va) ∈ xs) (va : BitVec 64) : (true,va) ∈ xs ↔ va ∈ lost := by
    refine ⟨?_,sub va⟩
    intro mem
    apply Classical.byContradiction
    intro absent
    have extra : va :: lost ⊆ xs.map Prod.snd := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact List.mem_map.mpr ⟨_,mem,rfl⟩
      · exact List.mem_map.mpr ⟨_,sub x h,rfl⟩
    have bad := (List.nodup_cons.mpr ⟨absent,unique⟩).length_le_of_subset extra
    rw [List.length_map,len,List.length_cons,size] at bad
    omega
  have len : bytes.length = 16 := by
    have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs j => xs.take j) (by intro j; simp) (by intros; rfl) (by intros; rfl) m).2.1
    exact (congrArg List.length eq).trans ((List.length_map _).trans full)
  have accLen : accesses.length = 16 := (List.length_map _).trans full
  have spec := cover bytes len (fun va hv => List.take_subset m bytes (both va hv).1)
  have len₂ : bytes₂.length = 16 := by
    have eq := (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project
      (fun xs j => xs.take j) (by intro j; simp) (by intros; rfl) (by intros; rfl) n).2.1
    exact (congrArg List.length eq).trans ((List.length_map _).trans full₂)
  have accLen₂ : accesses₂.length = 16 := (List.length_map _).trans full₂
  have spec₂ := cover bytes₂ len₂ (fun va hv => List.take_subset n bytes₂ (both va hv).2)
  have sets (va) : (true,va) ∈ bytes.take 16 ↔ (true,va) ∈ bytes₂.take 16 := by
    rw [List.take_of_length_le (Nat.le_of_eq len),List.take_of_length_le (Nat.le_of_eq len₂)]
    exact (spec va).trans (spec₂ va).symm
  have order : bytes.take 16 = bytes₂.take 16 ∧ accesses.take 16 = accesses₂.take 16 :=
    gb10_sve_commit_order H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ left right 16 16 sets
  rw [List.take_of_length_le (Nat.le_of_eq len),List.take_of_length_le (Nat.le_of_eq len₂),
    List.take_of_length_le (Nat.le_of_eq accLen),List.take_of_length_le (Nat.le_of_eq accLen₂)] at order
  exact order

end IsaWitness.Chip.GB10
end
