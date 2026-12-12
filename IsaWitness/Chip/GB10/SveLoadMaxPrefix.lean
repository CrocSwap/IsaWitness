/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadIndexExact
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveByteCut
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
theorem gb10_sve_load_max_prefix {real : Type} [SailReal real]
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
    (p₂.key = ld1bBrKey ∨ p₂.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let rows₂ := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    rows.length = 15 → rows₂.length = 15 →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_read vb 1 e v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ m n, 0 < m → 0 < n →
        ((rows.take m).map addr = (rows₂.take n).map addr → va = vb) ∧
        (rows.take m = rows₂.take n → va = vb) := by
  intro above above₂ load load₂ rows rows₂ addr full full₂
  have pos : 0 < rows.length := by omega
  have pos₂ : 0 < rows₂.length := by omega
  obtain ⟨va,u,z,d,call,exactA⟩ :=
    gb10_sve_load_index_exact H matched host wb aligned view p hp hit ok above pos load
  obtain ⟨vb,v,t,e,call₂,exactB⟩ :=
    gb10_sve_load_index_exact H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ pos₂ load₂
  refine ⟨va,vb,u,z,v,t,d,e,call,call₂,?_⟩
  intro m n pm pn
  have recover (same : (rows.take m).map addr = (rows₂.take n).map addr) : va = vb := by
    have first := congrArg (fun xs => xs[0]?) same
    change ((rows.take m).map addr)[0]? = ((rows₂.take n).map addr)[0]? at first
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_take,List.getElem?_take,
      ite_eq_left pm,ite_eq_left pn,List.getElem?_eq_getElem pos,List.getElem?_eq_getElem pos₂] at first
    have eq : addr rows[0] = addr rows₂[0] := Option.some.inj first
    have a : addr rows[0] = va - 15#64 := by
      exact (exactA full 0 pos).2.trans (by change va - BitVec.ofNat 64 (rows.length - 0) = _; rw [full])
    have b : addr rows₂[0] = vb - 15#64 := by
      exact (exactB full₂ 0 pos₂).2.trans (by change vb - BitVec.ofNat 64 (rows₂.length - 0) = _; rw [full₂])
    rw [a,b] at eq
    simpa only [BitVec.sub_add_cancel] using congrArg (fun x => x + 15#64) eq
  exact ⟨recover,fun h => recover (congrArg (List.map addr) h)⟩

end IsaWitness.Chip.GB10
end
