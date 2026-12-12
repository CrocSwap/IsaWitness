/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveMaxPendingUnique
public import IsaWitness.Chip.GB10.SveProbeLoss
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_loss_injective {real : Type} [SailReal real]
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
      lost.length = 16 →
      let addrs := (dataVATraceV3 (eventDelta s final)).map Prod.fst
      let addrs₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst
      lost.Perm (addrs.map project) ∧ lost.Perm (addrs₂.map project₂) ∧
      (∀ a ∈ addrs, ∀ b ∈ addrs, project a = project b → a = b) ∧
      (∀ a ∈ addrs₂, ∀ b ∈ addrs₂, project₂ a = project₂ b → a = b) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden size addrs addrs₂
  obtain ⟨_,_,both⟩ := gb10_sve_probe_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden
  have cover (xs : List (Bool × BitVec 64)) (k : Nat) (addresses : List (Option Nat))
      (f : Option Nat → BitVec 64) (lim : addresses.length ≤ 16)
      (eq : xs.map Prod.snd = addresses.map f) (sub : ∀ va ∈ lost, (true,va) ∈ xs.take k) :
      lost.Perm (addresses.map f) := by
    have inc : lost ⊆ addresses.map f := by
      rw [← eq]
      intro va hv
      exact List.mem_map.mpr ⟨_,List.mem_of_mem_take (sub va hv),rfl⟩
    have le := unique.length_le_of_subset inc
    apply perm_of_cover unique inc
    rw [List.length_map] at le ⊢
    omega
  have inj (f : Option Nat → BitVec 64) (xs : List (Option Nat)) (nd : (xs.map f).Nodup) :
      ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      intro a ha b hb eq
      rcases List.mem_cons.mp ha with rfl | l <;> rcases List.mem_cons.mp hb with rfl | r
      · rfl
      · exact (nd.1 (List.mem_map.mpr ⟨_,r,eq.symm⟩)).elim
      · exact (nd.1 (List.mem_map.mpr ⟨_,l,eq⟩)).elim
      · exact ih nd.2 a l b r eq
  have left : lost.Perm (addrs.map project) := by
    apply cover bytes m addrs project _ _ (fun va h => (both va h).1)
    · unfold addrs
      rw [List.length_map]
      exact (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
    · have e := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) m).2.1
      exact (congrArg (List.map Prod.snd) e).trans (by unfold addrs; rw [List.map_map,List.map_map]; rfl)
  have right : lost.Perm (addrs₂.map project₂) := by
    apply cover bytes₂ n addrs₂ project₂ _ _ (fun va h => (both va h).2)
    · unfold addrs₂
      rw [List.length_map]
      exact (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).1
    · have e := (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) n).2.1
      exact (congrArg (List.map Prod.snd) e).trans (by unfold addrs₂; rw [List.map_map,List.map_map]; rfl)
  exact ⟨left,right,inj _ _ (unique.perm left),inj _ _ (unique.perm right)⟩

end IsaWitness.Chip.GB10
end
