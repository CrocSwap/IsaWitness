/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedNoAlias
public import IsaWitness.Chip.GB10.SveByteEvents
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
theorem gb10_sve_mixed_cut_disjoint {real : Type} [SailReal real]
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
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (15 ≤ (va - vb).toNat → 15 ≤ (vb - va).toNat →
        let flat := fun rows : List (Option Nat × Nat × Bool) =>
          (rows.map fun r => (r.2.2,addr r,r.2.1)).flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        ∀ m n, ∀ x ∈ (flat xs).take m, ∀ y ∈ (flat ys).take n, x.2 ≠ y.2) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,apart⟩ :=
    gb10_sve_mixed_no_alias H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro ab ba flat m n x hx y hy
  have source (rows : List (Option Nat × Nat × Bool)) (unitSize : ∀ r ∈ rows, r.2.1 = 1) (a) (ha : a ∈ flat rows) :
      ∃ r ∈ rows, addr r = a.2 := by
    obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have lt : i < r.2.1 := List.mem_range.mp hi
    rw [unitSize r hr] at lt
    exact ⟨r,hr,by simp [show i = 0 by omega]⟩
  have l : ∀ r ∈ xs, r.2.1 = 1 := by
    intro r hr
    obtain ⟨_,_,rfl,_⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 r hr
    rfl
  have g : ∀ r ∈ ys, r.2.1 = 1 := by
    intro r hr
    obtain ⟨_,_,rfl,_⟩ := (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 r hr
    rfl
  obtain ⟨r,hr,rx⟩ := source xs l x (List.mem_of_mem_take hx)
  obtain ⟨q,hq,qy⟩ := source ys g y (List.mem_of_mem_take hy)
  rw [← rx,← qy]
  exact apart ab ba r hr q hq

end IsaWitness.Chip.GB10
end
