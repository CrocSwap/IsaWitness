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
theorem gb10_sve_load_max_trace {real : Type} [SailReal real]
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
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) → (p₂.key = ld1bBrKey ∨ p₂.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < rows.length → 0 < rows₂.length →
    ∃ (va vb : BitVec 64) (u z u₂ z₂ : State) (d d₂ : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_read vb 1 d₂ u₂ = .error (.User (.Error_ExceptionTaken ())) z₂ ∧
      (va = vb → rows.length = 15 → rows₂.length = 15 → rows.map addr = rows₂.map addr) := by
  intro above above₂ load load₂ rows rows₂ addr pos pos₂
  obtain ⟨va,u,z,d,call,left⟩ :=
    gb10_sve_load_index_both H matched host wb aligned view p hp hit ok above pos load
  obtain ⟨vb,u₂,z₂,d₂,call₂,right⟩ :=
    gb10_sve_load_index_both H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ load₂
  refine ⟨va,vb,u,z,u₂,z₂,d,d₂,call,call₂,?_⟩
  intro eq full full₂
  subst vb
  apply List.ext_getElem (by simp [full,full₂])
  intro i hi hj
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  apply (BitVec.sub_right_inj va).mp
  apply BitVec.eq_of_toNat_eq
  have a : rows.length - i ≤ (va - addr rows[i]).toNat ∧
      (va - addr rows[i]).toNat + i ≤ 15 := left i hi
  have b : rows₂.length - i ≤ (va - addr rows₂[i]).toNat ∧
      (va - addr rows₂[i]).toNat + i ≤ 15 := right i hj
  omega

end IsaWitness.Chip.GB10
end
