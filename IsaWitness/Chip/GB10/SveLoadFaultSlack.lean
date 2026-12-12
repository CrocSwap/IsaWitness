/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexBoth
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
theorem gb10_sve_load_fault_slack {real : Type} [SailReal real]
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
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    final₂.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length →
    (p₂.key = ld1bBrKey ∨ p₂.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_read vb 1 e v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ i (hi : i < rows.length) (hj : i < rows₂.length),
        addr rows[i] = addr rows₂[i] →
        let x := addr rows[i]
        (va - x).toNat ≤ (vb - x).toNat + (15 - rows₂.length) ∧
        (vb - x).toNat ≤ (va - x).toNat + (15 - rows.length) ∧
        min (va - vb).toNat (vb - va).toNat ≤ 15 - min rows.length rows₂.length ∧
        (rows.length = 15 → rows₂.length = 15 → va = vb) := by
  intro above pos isLoad above₂ pos₂ isLoad₂ rows rows₂ addr
  obtain ⟨va,u,z,d,call,index⟩ :=
    gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above pos isLoad
  obtain ⟨vb,v,t,e,call₂,index₂⟩ :=
    gb10_sve_load_index_both H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ isLoad₂
  refine ⟨va,vb,u,z,v,t,d,e,call,call₂,?_⟩
  intro i hi hj same x
  have l : rows.length - i ≤ (va - x).toNat ∧ (va - x).toNat + i ≤ 15 := index i hi
  have r : rows₂.length - i ≤ (vb - addr rows₂[i]).toNat ∧
      (vb - addr rows₂[i]).toNat + i ≤ 15 := index₂ i hj
  rw [← same] at r
  change rows₂.length - i ≤ (vb - x).toNat ∧ (vb - x).toNat + i ≤ 15 at r
  refine ⟨by omega,by omega,?_⟩
  have xx := x.isLt
  have aa := va.isLt
  have bb := vb.isLt
  simp only [BitVec.toNat_sub] at l r ⊢
  constructor
  · omega
  intro full full₂
  apply BitVec.eq_of_toNat_eq
  omega

end IsaWitness.Chip.GB10
end
