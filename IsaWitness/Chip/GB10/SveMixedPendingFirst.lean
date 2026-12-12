/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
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
theorem gb10_sve_mixed_pending_first {real : Type} [SailReal real]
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
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) → (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < rows.length → 0 < rows₂.length →
    ∃ (va vb : BitVec 64) (u z u₂ z₂ : State) (d d₂ : AccessDescriptor) (b : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 d₂ b u₂ = .error (.User (.Error_ExceptionTaken ())) z₂ ∧
      (15 ≤ (vb - va).toNat → ∀ n, va ∈ (rows₂.take n).map addr →
        0 < n ∧ ∃ first tail, rows₂ = first :: tail ∧ addr first = va ∧
          (vb - addr first).toNat = 15) := by
  intro above above₂ load store rows rows₂ addr pos pos₂
  obtain ⟨va,u,z,d,call,_,_⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos load
  obtain ⟨vb,u₂,z₂,d₂,b,call₂,index⟩ :=
    gb10_sve_store_index H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ store
  refine ⟨va,vb,u,z,u₂,z₂,d,d₂,b,call,call₂,?_⟩
  intro sep n mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.getElem_take] at eq
  rw [List.length_take] at hi
  have h : i < rows₂.length := by omega
  have lim : (vb - addr rows₂[i]).toNat + i ≤ 15 := (index i h).2
  rw [eq] at lim
  have zero : i = 0 := by omega
  subst i
  refine ⟨by omega,rows₂[0],rows₂.drop 1,?_,eq,?_⟩
  · exact (List.getElem_cons_drop h).symm
  · rw [eq]; omega

end IsaWitness.Chip.GB10
end
