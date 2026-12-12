/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
theorem gb10_sve_mixed_all_preserved {real : Type} [SailReal real]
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
      (15 ≤ (va - vb).toNat → 16 ≤ (vb - va).toNat →
        ∀ (α : Type) (old new : BitVec 64 → α) (n : Nat),
          let accesses := rows₂.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
          copy va = old va ∧ ∀ r ∈ rows, copy (addr r) = old (addr r)) := by
  intro above above₂ load store rows rows₂ addr pos pos₂
  obtain ⟨va,u,z,d,call,_,left⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos load
  obtain ⟨vb,u₂,z₂,d₂,b,call₂,_,right⟩ :=
    gb10_sve_store_next_va H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ store
  refine ⟨va,vb,u,z,u₂,z₂,d,d₂,b,call,call₂,?_⟩
  intro ab ba α old new n accesses bytes copy
  have preserved (x : BitVec 64) (hx : (va - x).toNat ≤ 15) : copy x = old x := by
    apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      store (fun a => BitVec.ofNat 64 (a.getD 0)) old new n x).2.2
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    have other : 0 < (vb - addr q).toNat ∧ (vb - addr q).toNat ≤ 15 :=
      right q (List.mem_of_mem_take hq)
    change addr q = x at eq
    rw [eq] at other
    have a := va.isLt
    have bnd := vb.isLt
    have c := x.isLt
    simp only [BitVec.toNat_sub] at hx other ab ba
    omega
  exact ⟨preserved va (by simp),fun r hr => preserved _ (left r hr).2⟩

end IsaWitness.Chip.GB10
end
