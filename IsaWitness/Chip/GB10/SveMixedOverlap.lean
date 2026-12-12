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
theorem gb10_sve_mixed_overlap {real : Type} [SailReal real]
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
      ((∃ r ∈ xs, ∃ s' ∈ ys, addr r = addr s') ↔
        (va - vb).toNat < 15 ∨ (vb - va).toNat < 15) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,a⟩ := gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  have left (i) (hi : i < xs.length) : (va - addr xs[i]).toNat = 15 - i := by
    have h : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i hi
    omega
  have right (i) (hi : i < ys.length) : (vb - addr ys[i]).toNat = 15 - i := by
    have h : ys.length - i ≤ (vb - addr ys[i]).toNat ∧ (vb - addr ys[i]).toNat + i ≤ 15 := b i hi
    omega
  have closePair (x y r s' : BitVec 64) (h : (x - y).toNat < 15)
      (p : (x - r).toNat = 15) (q : (y - s').toNat = 15 - (x - y).toNat) : r = s' := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    have hr := r.isLt
    have hs := s'.isLt
    simp only [BitVec.toNat_sub] at h p q
    omega
  constructor
  · rintro ⟨r,hr,s',hs,eq⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
    have p := left i hi
    have q := right j hj
    rw [eq] at p
    have hx := va.isLt
    have hy := vb.isLt
    have hs := (addr ys[j]).isLt
    simp only [BitVec.toNat_sub] at p q ⊢
    omega
  · rintro (h | h)
    · have hj : (va - vb).toNat < ys.length := by omega
      exact ⟨xs[0],List.getElem_mem ..,ys[(va - vb).toNat],List.getElem_mem ..,
        closePair va vb _ _ h (left 0 px) (right _ hj)⟩
    · have hi : (vb - va).toNat < xs.length := by omega
      exact ⟨xs[(vb - va).toNat],List.getElem_mem ..,ys[0],List.getElem_mem ..,
        (closePair vb va _ _ h (right 0 py) (left _ hi)).symm⟩

end IsaWitness.Chip.GB10
end
