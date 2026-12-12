/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullStart
public import IsaWitness.Chip.GB10.SveFlatUnique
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
theorem gb10_sve_tail_visible {real : Type} [SailReal real]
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
    (dataVATraceV3 (eventDelta s final)).length = 16 →
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    ∀ project₂ : Option Nat → BitVec 64,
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
    ∃ start : BitVec 64,
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,true) ∧
      ∀ (n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      (bytes₂.take n).length ≤ 14 →
      (∀ va ∈ (bytes.take 14).map Prod.snd, (true,va) ∈ bytes₂.take n) →
      let after := fun payload => commit bytes₂ (commit bytes before payload 16) peer n
      after low (start + 14#64) ≠ after high (start + 14#64) ∧
      after low (start + 15#64) ≠ after high (start + 15#64) := by
  intro store full project project₂ accesses accesses₂ flat bytes bytes₂ commit
  obtain ⟨start,wr,first,tr,_⟩ := gb10_sve_full_start H matched host wb aligned view p hp hit ok full
  obtain ⟨_,eq⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store _
    (List.mem_of_getElem? (i := 0) (by rw [← List.head?_eq_getElem?]; exact first))
  have dir : wr = true := congrArg (fun r => r.2.2) eq
  subst wr
  refine ⟨start,first,?_⟩
  intro n before peer low high sep bound covered after
  have shape : bytes = (List.range' 0 16).map (fun i : Nat => (true,start + BitVec.ofInt 64 i)) := by
    have e : bytes = (dataVATraceV3 (eventDelta s final)).map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 0).2.1
    rw [e,tr,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,project,Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have size : bytes.length = 16 := by rw [shape,List.length_map,List.length_range']
  have tailEq : bytes.drop 14 = [(true,start + 14#64),(true,start + 15#64)] := by
    rw [shape]
    rfl
  let prefixVA := (bytes.take 14).map Prod.snd
  have unique : (bytes.map Prod.snd).Nodup :=
    (gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).1
  rw [← List.take_append_drop 14 bytes,List.map_append,tailEq] at unique
  obtain ⟨nodup,_,disjoint⟩ := List.pairwise_append.mp unique
  have visible (va : BitVec 64) (mem : (true,va) ∈ bytes.drop 14) :
      after low va ≠ after high va := by
    apply ((gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ 16 n before peer low high sep).1 va).mpr
    constructor
    · change (true,va) ∈ bytes.take 16
      rw [List.take_of_length_le (by omega)]
      exact List.mem_of_mem_drop mem
    intro hidden
    have fresh : va ∉ prefixVA := by
      intro h
      rw [tailEq] at mem
      exact disjoint va h va (List.mem_map.mpr ⟨_,mem,rfl⟩) rfl
    have distinct : (va :: prefixVA).Nodup := List.nodup_cons.mpr ⟨fresh,nodup⟩
    have sub : va :: prefixVA ⊆ (bytes₂.take n).map Prod.snd := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact List.mem_map.mpr ⟨_,hidden,rfl⟩
      · exact List.mem_map.mpr ⟨_,covered a h,rfl⟩
    have limit := distinct.length_le_of_subset sub
    unfold prefixVA at limit
    rw [List.length_cons,List.length_map,List.length_map,List.length_take] at limit
    omega
  exact ⟨visible _ (by rw [tailEq]; simp),visible _ (by rw [tailEq]; simp)⟩

end IsaWitness.Chip.GB10
end
