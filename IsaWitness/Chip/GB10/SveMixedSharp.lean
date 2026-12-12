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
theorem gb10_sve_mixed_sharp {real : Type} [SailReal real]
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
      (min (vb - va).toNat (va - vb).toNat = 14 →
        ∃ shared : BitVec 64, shared ∈ xs.map addr ∧ shared ∈ ys.map addr ∧
          (shared + 1#64 = va ∨ shared + 1#64 = vb) ∧
          ∀ other ∈ xs.map addr, other ∈ ys.map addr → other = shared) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,a⟩ := gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro gap
  have vx := va.isLt
  have vy := vb.isLt
  have boundsX (r) (h : r ∈ xs) : 1 ≤ (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have h₁ : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i hi
    omega
  have boundsY (r) (h : r ∈ ys) : 1 ≤ (vb - addr r).toNat ∧ (vb - addr r).toNat ≤ 15 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have h₁ : ys.length - i ≤ (vb - addr ys[i]).toNat ∧ (vb - addr ys[i]).toNat + i ≤ 15 := b i hi
    omega
  have endX (i) (h : i < xs.length) : (va - addr xs[i]).toNat = 15 - i := by
    have h₁ : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i h
    omega
  have endY (i) (h : i < ys.length) : (vb - addr ys[i]).toNat = 15 - i := by
    have h₁ : ys.length - i ≤ (vb - addr ys[i]).toNat ∧ (vb - addr ys[i]).toNat + i ≤ 15 := b i h
    omega
  let i := if (vb - va).toNat = 14 then 14 else 0
  let j := 14 - i
  have hi : i < xs.length := by unfold i; split <;> omega
  have hj : j < ys.length := by unfold j; omega
  have ax := endX i hi
  have ay := endY j hj
  have xx := (addr xs[i]).isLt
  have yy := (addr ys[j]).isLt
  have orient : ((vb - va).toNat = 14 ∧ i = 14 ∧ j = 0) ∨
      ((va - vb).toNat = 14 ∧ i = 0 ∧ j = 14) := by
    unfold j i
    split <;> omega
  simp only [BitVec.toNat_sub] at ax ay orient
  have eq : addr xs[i] = addr ys[j] := by apply BitVec.eq_of_toNat_eq; omega
  refine ⟨addr xs[i],List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩,
    List.mem_map.mpr ⟨_,List.getElem_mem hj,eq.symm⟩,?_,?_⟩
  · rcases orient with h | h
    · left; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add,show (1#64).toNat = 1 from rfl]; omega
    · right; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add,show (1#64).toNat = 1 from rfl]; omega
  intro other hx hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,e⟩ := List.mem_map.mp hy
  have l := boundsX r hr
  have rgt := boundsY q hq
  rw [e] at rgt
  have rr := (addr r).isLt
  simp only [BitVec.toNat_sub] at l rgt
  apply BitVec.eq_of_toNat_eq
  omega

end IsaWitness.Chip.GB10
end
