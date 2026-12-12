/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeVisible
public import IsaWitness.Chip.GB10.SveCommitOrder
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
theorem gb10_sve_loss_equal {real : Type} [SailReal real]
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
      let after := fun payload => commit bytes₂ (commit bytes before payload m) peer n
      let xs := bytes.take m
      let ys := bytes₂.take n
      xs.length = ys.length → (after low = after high ↔ xs = ys) := by
  intro store project accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep after xs ys len
  have law : after low = after high ↔ ∀ va, (true,va) ∈ xs → (true,va) ∈ ys :=
    (gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project m n before peer low high sep).2
  rw [law]
  refine ⟨?_,fun eq va h => eq ▸ h⟩
  intro cover
  have dir (r) (mem : r ∈ xs) : r.1 = true := by
    have all : r ∈ bytes := List.mem_of_mem_take mem
    have e : bytes = (dataVATraceV3 (eventDelta s final)).map (fun t => (t.2.2,project t.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun zs k => zs.take k) (fun _ => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) m).2.1
    rw [e] at all
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp all
    obtain ⟨_,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store t h
    rfl
  have sub : xs ⊆ ys := by
    rintro ⟨wr,va⟩ h
    have eq : wr = true := dir _ h
    subst wr
    exact cover _ h
  have unique : (xs.map Prod.snd).Nodup :=
    ((gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).2 _ (List.take_prefix m bytes)).1
  have nd : xs.Nodup := (List.pairwise_map.mp unique).imp (fun h eq => h (congrArg Prod.snd eq))
  have back : ys ⊆ xs := by
    intro x h
    apply Classical.byContradiction
    intro miss
    have incl : x :: xs ⊆ ys := List.cons_subset.mpr ⟨h,sub⟩
    have le := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset incl
    rw [List.length_cons] at le
    omega
  by_cases empty : xs = []
  · have zero : ys.length = 0 := by rw [← len,empty]; rfl
    exact empty.trans (List.eq_nil_of_length_eq_zero zero).symm
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil xs empty
  have all : r ∈ bytes₂ := List.mem_of_mem_take (sub hr)
  have e : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun t => (t.2.2,project t.1)) :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project
      (fun zs k => zs.take k) (fun _ => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) n).2.1
  rw [e] at all
  have wr := dir r hr
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp all
  obtain ⟨a,b,rfl,key⟩ := (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 t h
  change b = true at wr
  subst b
  exact (gb10_sve_commit_order H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store key m n
    (fun va => ⟨cover va,fun h => back h⟩)).1

end IsaWitness.Chip.GB10
end
