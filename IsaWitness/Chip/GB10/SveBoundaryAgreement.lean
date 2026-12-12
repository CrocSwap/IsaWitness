/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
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
theorem gb10_sve_boundary_agreement {real : Type} [SailReal real]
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
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) → (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < rows.length → 0 < rows₂.length →
    ∃ (va vb : BitVec 64) (u z u₂ z₂ : State) (d d₂ : AccessDescriptor) (a b : BitVec 8),
    ∃ pre last pre₂ last₂,
      Mem_set va 1 d a u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 d₂ b u₂ = .error (.User (.Error_ExceptionTaken ())) z₂ ∧
      rows = pre ++ [last] ∧ rows₂ = pre₂ ++ [last₂] ∧
      ((addr last).toNat % 4096 = (addr last₂).toNat % 4096 →
        va.toNat % 4096 = vb.toNat % 4096 →
        (va - addr last).toNat = (vb - addr last₂).toNat ∧
        ((addr last).toNat / 64 = va.toNat / 64 ↔ (addr last₂).toNat / 64 = vb.toNat / 64) ∧
        ((addr last).toNat / 4096 = va.toNat / 4096 ↔ (addr last₂).toNat / 4096 = vb.toNat / 4096)) := by
  intro above above₂ store store₂ rows rows₂ addr pos pos₂
  obtain ⟨va,u,z,d,a,pre,last,call,split,near,_⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  obtain ⟨vb,u₂,z₂,d₂,b,pre₂,last₂,call₂,split₂,near₂,_⟩ :=
    gb10_sve_nearest_store H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ store₂
  refine ⟨va,vb,u,z,u₂,z₂,d,d₂,a,b,pre,last,pre₂,last₂,call,call₂,split,split₂,?_⟩
  intro lo hi
  have left : (va - addr last).toNat ≤ 15 := (near last (by rw [split]; simp)).2
  have right : (vb - addr last₂).toNat ≤ 15 := (near₂ last₂ (by rw [split₂]; simp)).2
  have classify (x y : BitVec 64) (bound : (y - x).toNat ≤ 15) :
      (y - x).toNat = (4096 + y.toNat % 4096 - x.toNat % 4096) % 4096 ∧
      (x.toNat / 64 = y.toNat / 64 ↔ x.toNat % 4096 / 64 = y.toNat % 4096 / 64) ∧
      (x.toNat / 4096 = y.toNat / 4096 ↔ x.toNat % 4096 ≤ y.toNat % 4096) := by
    have h := x.isLt
    have k := y.isLt
    rw [BitVec.toNat_sub] at bound ⊢
    omega
  obtain ⟨g,l,pag⟩ := classify _ _ left
  obtain ⟨g₂,l₂,pag₂⟩ := classify _ _ right
  rw [g,g₂,l,l₂,pag,pag₂,lo,hi]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

end IsaWitness.Chip.GB10
end
