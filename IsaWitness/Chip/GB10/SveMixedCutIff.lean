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
theorem gb10_sve_mixed_cut_iff {real : Type} [SailReal real]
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
      ∀ m n : Nat, 0 < m → 0 < n →
        ((xs.take m).map addr = (ys.take n).map addr ↔ va = vb ∧ min m 15 = min n 15) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,a⟩ := gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  have same (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
      va = vb ↔ addr xs[i] = addr ys[i] := by
    have ax : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i hx
    have ay : ys.length - i ≤ (vb - addr ys[i]).toNat ∧ (vb - addr ys[i]).toNat + i ≤ 15 := b i hy
    have vx := va.isLt
    have vy := vb.isLt
    have xx := (addr xs[i]).isLt
    have yy := (addr ys[i]).isLt
    simp only [BitVec.toNat_sub] at ax ay
    constructor
    · intro h
      rw [h] at ax
      apply BitVec.eq_of_toNat_eq
      omega
    · intro h
      rw [h] at ax
      apply BitVec.eq_of_toNat_eq
      omega
  intro m n hm hn
  constructor
  · intro eq
    have len := congrArg List.length eq
    simp only [List.length_map,List.length_take,lx,ly] at len
    refine ⟨(same 0 px py).mpr ?_,len⟩
    have head := congrArg (fun l => l[0]?) eq
    simpa [List.getElem?_take,hm,hn,List.getElem?_eq_getElem px,List.getElem?_eq_getElem py] using head
  rintro ⟨equal,len⟩
  apply List.ext_getElem
  · simpa only [List.length_map,List.length_take,lx,ly] using len
  intro i hi hj
  simp only [List.length_map,List.length_take] at hi hj
  simpa only [List.getElem_map,List.getElem_take] using
    (same i (by omega) (by omega)).mp equal

end IsaWitness.Chip.GB10
end
