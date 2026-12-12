/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_pending_split {real : Type} [SailReal real]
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
    0 < xs.length → ys.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ((vb - va).toNat = 15 →
        ∀ (α : Type) (old new : BitVec 64 → α) (n : Nat), 0 < n →
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
          copy va = new va ∧ ∀ r ∈ xs, copy (addr r) = old (addr r)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  have py' : 0 < ys.length := by omega
  obtain ⟨va,u,z,d,ld,_,near⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py' isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro gap α old new n hn accesses bytes copy
  constructor
  case right =>
    intro r hr
    apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun x => BitVec.ofNat 64 (x.getD 0)) old new n (addr r)).2.2
    intro mem
    have hh : addr r ∈ (ys.take n).map addr := mem
    obtain ⟨i,hi,same⟩ := List.getElem_of_mem hh
    rw [List.getElem_map,List.getElem_take] at same
    rw [List.length_map,List.length_take] at hi
    have hi' : i < ys.length := by omega
    have upper : (vb - addr ys[i]).toNat + i ≤ 15 := (b i hi').2
    rw [same] at upper
    have close : 0 < (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15 := near r hr
    have av := va.isLt
    have bv := vb.isLt
    have rv := (addr r).isLt
    simp only [BitVec.toNat_sub] at close upper gap
    omega
  have lower : ys.length - 0 ≤ (vb - addr ys[0]).toNat ∧ (vb - addr ys[0]).toNat + 0 ≤ 15 := b 0 py'
  have eq : addr ys[0] = va := by
    have av := va.isLt
    have bv := vb.isLt
    have yv := (addr ys[0]).isLt
    simp only [BitVec.toNat_sub] at gap lower
    apply BitVec.eq_of_toNat_eq
    omega
  apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    isStore (fun x => BitVec.ofNat 64 (x.getD 0)) old new n va).2.1
  refine List.mem_map.mpr ⟨ys[0],?_,eq⟩
  have h : 0 < (ys.take n).length := by rw [List.length_take]; omega
  have m := List.getElem_mem h
  rw [List.getElem_take] at m
  exact m

end IsaWitness.Chip.GB10
end
