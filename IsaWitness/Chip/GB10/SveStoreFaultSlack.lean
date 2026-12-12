/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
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
theorem gb10_sve_store_fault_slack {real : Type} [SailReal real]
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
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8),
      Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e b₂ v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ i (hi : i < xs.length) (hj : i < ys.length), addr xs[i] = addr ys[i] →
        ((vb - va).toNat ≤ 15 - xs.length ∨ (va - vb).toNat ≤ 15 - ys.length) ∧
        min (va - vb).toNat (vb - va).toNat ≤ 15 - min xs.length ys.length := by
  intro above above₂ store store₂ xs ys addr px py
  obtain ⟨va,u,z,d,b₁,st,a⟩ :=
    gb10_sve_store_index H matched host wb aligned view p hp hit ok above px store
  obtain ⟨vb,v,t,e,b₂,st₂,b⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py store₂
  refine ⟨va,vb,u,z,v,t,d,e,b₁,b₂,st,st₂,?_⟩
  intro i hi hj same
  have ax : xs.length - i ≤ (va - addr xs[i]).toNat ∧ (va - addr xs[i]).toNat + i ≤ 15 := a i hi
  have ay : ys.length - i ≤ (vb - addr ys[i]).toNat ∧ (vb - addr ys[i]).toNat + i ≤ 15 := b i hj
  rw [same] at ax
  have x := va.isLt
  have y := vb.isLt
  have q := (addr ys[i]).isLt
  simp only [BitVec.toNat_sub] at ax ay ⊢
  omega

end IsaWitness.Chip.GB10
end
