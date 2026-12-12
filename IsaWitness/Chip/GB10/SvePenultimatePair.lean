/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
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
theorem gb10_sve_penultimate_pair {real : Type} [SailReal real]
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
    ∀ first rest first₂ rest₂,
      dataVATraceV3 (eventDelta s final) = first :: rest →
      dataVATraceV3 (eventDelta s₂ final₂) = first₂ :: rest₂ →
      first.1 = first₂.1 →
      let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
      (∃ row ∈ first :: rest, (addr row - addr first).toNat = 13) →
      (∃ row ∈ first₂ :: rest₂, (addr row - addr first₂).toNat = 13) →
      ∃ va vb : BitVec 64,
      (va = vb ∨ va = vb + 1#64 ∨ vb = va + 1#64) ∧
      (va = addr first + 14#64 ∨ va = addr first + 15#64) ∧
      (vb = addr first + 14#64 ∨ vb = addr first + 15#64) ∧
      (∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z)) ∧
      (∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s₂ sF sX drawn w₂ ∧
        (__DecodeExecute (real := real) .__A64 w₂ : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read vb 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set vb 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z)) := by
  intro above above₂ first rest first₂ rest₂ tr tr₂ same addr obs obs₂
  obtain ⟨a,bound,prior,call⟩ := gb10_sve_fault_range H matched host wb aligned view p hp hit ok
    above first rest tr
  obtain ⟨b,bound₂,prior₂,call₂⟩ := gb10_sve_fault_range H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    above₂ first₂ rest₂ tr₂
  have pin (x y : BitVec 64) (lo : 13 < (x - y).toNat) (hi : (x - y).toNat ≤ 15) :
      x = y + 14#64 ∨ x = y + 15#64 := by
    rcases (show (x - y).toNat = 14 ∨ (x - y).toNat = 15 by omega) with h | h
    · have d : x - y = 14#64 := BitVec.eq_of_toNat_eq h
      left
      rw [BitVec.add_comm,← d,BitVec.sub_add_cancel]
    · have d : x - y = 15#64 := BitVec.eq_of_toNat_eq h
      right
      rw [BitVec.add_comm,← d,BitVec.sub_add_cancel]
  obtain ⟨row,h,e⟩ := obs
  obtain ⟨row₂,h₂,e₂⟩ := obs₂
  have pa := pin a (addr first) (e ▸ prior row h) bound
  have pb := pin b (addr first₂) (e₂ ▸ prior₂ row₂ h₂) bound₂
  have starts : addr first = addr first₂ := by unfold addr; rw [same]
  rw [← starts] at pb
  refine ⟨a,b,?_,pa,pb,call,call₂⟩
  rcases pa with ha | ha <;> rcases pb with hb | hb <;> rw [ha,hb]
  · exact .inl rfl
  · exact .inr (.inr (by rw [BitVec.add_assoc]; rfl))
  · exact .inr (.inl (by rw [BitVec.add_assoc]; rfl))
  · exact .inl rfl

end IsaWitness.Chip.GB10
end
