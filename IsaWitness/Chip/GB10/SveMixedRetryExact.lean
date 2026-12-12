/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexBoth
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
theorem gb10_sve_mixed_retry_exact {real : Type} [SailReal real]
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
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    xs.length = 15 → ys.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ((∀ x ∈ xs.map addr ++ [va], x ∉ (ys.take 15).map addr) ↔
        15 ≤ (va - vb).toNat ∧ 16 ≤ (vb - va).toNat) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,a⟩ := gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  have covers (rs : List (Option Nat × Nat × Bool)) (v : BitVec 64)
      (len : rs.length = 15)
      (idx : ∀ i (hi : i < rs.length), rs.length - i ≤ (v - addr rs[i]).toNat ∧
        (v - addr rs[i]).toNat + i ≤ 15) (x : BitVec 64) :
      x ∈ rs.map addr ↔ 1 ≤ (v - x).toNat ∧ (v - x).toNat ≤ 15 := by
    constructor
    · intro mem
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
      rw [List.getElem_map] at eq
      have h := idx i (by simpa using hi)
      rw [eq] at h
      rw [List.length_map] at hi
      omega
    · intro range
      let i := 15 - (v - x).toNat
      have hi : i < rs.length := by omega
      have h := idx i hi
      refine List.mem_map.mpr ⟨rs[i],List.getElem_mem hi,?_⟩
      have same : (v - addr rs[i]).toNat = (v - x).toNat := by omega
      have hv := v.isLt
      have hx := x.isLt
      have hr := (addr rs[i]).isLt
      simp only [BitVec.toNat_sub] at same
      apply BitVec.eq_of_toNat_eq
      omega
  rw [List.take_of_length_le (by omega : ys.length ≤ 15)]
  have av := va.isLt
  have bv := vb.isLt
  constructor
  · intro apart
    have h : 14 < ys.length := by omega
    let x := addr ys[14]
    have one : (vb - x).toNat = 1 := by
      have bound : ys.length - 14 ≤ (vb - x).toNat ∧ (vb - x).toNat + 14 ≤ 15 := b 14 h
      omega
    have xv := x.isLt
    have miss : ¬ (1 ≤ (va - x).toNat ∧ (va - x).toNat ≤ 15) :=
      fun r => apart x (List.mem_append_left _ ((covers xs va lx a x).mpr r))
        ((covers ys vb ly b x).mpr (by omega))
    have pending : ¬ (1 ≤ (vb - va).toNat ∧ (vb - va).toNat ≤ 15) :=
      fun r => apart va (by simp) ((covers ys vb ly b va).mpr r)
    simp only [BitVec.toNat_sub] at one miss pending ⊢
    omega
  · intro sep x hx hy
    have r := (covers ys vb ly b x).mp hy
    rcases List.mem_append.mp hx with hx | hx
    · have l := (covers xs va lx a x).mp hx
      have xv := x.isLt
      simp only [BitVec.toNat_sub] at l r sep
      omega
    · have eq : x = va := by simpa using hx
      rw [eq] at r
      omega
end IsaWitness.Chip.GB10
end
