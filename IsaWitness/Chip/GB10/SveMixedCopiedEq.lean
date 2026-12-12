/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
public import IsaWitness.Chip.GB10.SveMixedMax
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
theorem gb10_sve_mixed_copied_eq {real : Type} [SailReal real]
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
      (va = vb ↔ xs.map addr = ys.map addr) ∧
      ∀ (α : Type) (old new : BitVec 64 → α) (m n : Nat),
        let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
        let readVA := (xs.take m).map addr
        let writtenVA := (ys.take n).map addr
        (readVA.map old = readVA.map copy ↔ ∀ x ∈ readVA, x ∈ writtenVA → old x = new x) ∧
        (va = vb → readVA.map old = readVA.map copy →
          ∀ x ∈ (xs.take (min m n)).map addr, old x = new x) := by
  intro above above₂ isLoad isStore xs ys addr lx ly
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ := gb10_sve_mixed_max H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore lx ly
  change va = vb ↔ xs.map addr = ys.map addr at law
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law,?_⟩
  intro α old new m n accesses bytes copy readVA writtenVA
  have touched (x) : (true,x) ∈ bytes.take n ↔ x ∈ writtenVA :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ isStore
      (fun a => BitVec.ofNat 64 (a.getD 0)) old new n x).1
  have recover (eq : readVA.map old = readVA.map copy) (x) (h : x ∈ readVA) (w : x ∈ writtenVA) :
      old x = new x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    have e := congrArg (fun l => l[i]?) eq
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at e
    exact e.trans (ite_eq_left ((touched _).mpr w))
  refine ⟨⟨recover,?_⟩,?_⟩
  · intro agree
    apply List.map_congr_left
    intro x hx
    by_cases mem : x ∈ writtenVA
    · exact (agree x hx mem).trans (ite_eq_left ((touched x).mpr mem)).symm
    exact (ite_eq_right (fun h => mem ((touched x).mp h))).symm
  intro same eq x hx
  rw [List.map_take] at hx
  apply recover eq x
  · unfold readVA
    rw [List.map_take]
    rw [Nat.min_comm,← List.take_take] at hx
    exact List.mem_of_mem_take hx
  · unfold writtenVA
    rw [List.map_take,← law.mp same]
    rw [← List.take_take] at hx
    exact List.mem_of_mem_take hx

end IsaWitness.Chip.GB10
end
