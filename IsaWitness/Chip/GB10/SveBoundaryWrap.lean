/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_boundary_wrap {real : Type} [SailReal real]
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
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    final₂.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    let twin := fun va : BitVec 64 => (va.toNat / 4096,va.toNat / 64)
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (a b : BitVec 8),
      ∃ pre last pre₂ last₂,
      Mem_set va 1 d a u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e b v = .error (.User (.Error_ExceptionTaken ())) t ∧
      dataVATraceV3 (eventDelta s final) = pre ++ [last] ∧
      dataVATraceV3 (eventDelta s₂ final₂) = pre₂ ++ [last₂] ∧
      (2^64 - 15 ≤ (addr last).toNat → 2^64 - 15 ≤ (addr last₂).toNat →
        twin (addr last) = twin (addr last₂) ∧
        (twin va = twin vb ↔ (va.toNat < (addr last).toNat ↔ vb.toNat < (addr last₂).toNat)) ∧
        ((addr last).toNat ≤ va.toNat → vb.toNat < (addr last₂).toNat →
          va.toNat / 4096 ≠ vb.toNat / 4096 ∧ va.toNat / 64 ≠ vb.toNat / 64)) := by
  intro above pos store above₂ pos₂ store₂ addr twin
  obtain ⟨va,u,z,d,a,pre,last,call,split,near,_⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  obtain ⟨vb,v,t,e,b,pre₂,last₂,call₂,split₂,near₂,_⟩ :=
    gb10_sve_nearest_store H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ store₂
  refine ⟨va,vb,u,z,v,t,d,e,a,b,pre,last,pre₂,last₂,call,call₂,split,split₂,?_⟩
  intro top top₂
  have x : (va - addr last).toNat ≤ 15 := (near last (by rw [split]; simp)).2
  have y : (vb - addr last₂).toNat ≤ 15 := (near₂ last₂ (by rw [split₂]; simp)).2
  rw [BitVec.toNat_sub] at x y
  have l := (addr last).isLt
  have r := (addr last₂).isLt
  have aa := va.isLt
  have bb := vb.isLt
  simp only [twin,Prod.mk.injEq]
  omega

end IsaWitness.Chip.GB10
end
