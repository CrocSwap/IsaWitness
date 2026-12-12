/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultSpread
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
theorem gb10_sve_fourteen_pair {real : Type} [SailReal real]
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
    ∀ first rest first₂ rest₂, dataVATraceV3 (eventDelta s final) = first :: rest →
      dataVATraceV3 (eventDelta s₂ final₂) = first₂ :: rest₂ →
      first.1 = first₂.1 → (first :: rest).length = 14 → (first₂ :: rest₂).length = 14 →
      ∃ va va₂ : BitVec 64,
        (va = va₂ ∨ va = va₂ + 1#64 ∨ va₂ = va + 1#64) ∧
        (∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z)) ∧
        (∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s₂ sF sX drawn w₂ ∧
        (__DecodeExecute (real := real) .__A64 w₂ : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va₂ 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va₂ 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z)) := by
  intro above above₂ first rest first₂ rest₂ left right same size size₂
  obtain ⟨a,b,spread,call,call₂⟩ :=
    gb10_sve_fault_spread H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂
      first rest first₂ rest₂ left right same (by simp only [List.length_cons] at size size₂; omega)
  rw [size] at spread
  have next (x y : BitVec 64) (h : (x - y).toNat ≤ 1) : x = y ∨ x = y + 1#64 := by
    have cases : (x - y).toNat = 0 ∨ (x - y).toNat = 1 := by omega
    rcases cases with zero | one
    · have eq : x - y = 0#64 := BitVec.eq_of_toNat_eq zero
      have r := BitVec.sub_add_cancel x y
      rw [eq,BitVec.zero_add] at r
      exact .inl r.symm
    · have eq : x - y = 1#64 := BitVec.eq_of_toNat_eq one
      right
      rw [← eq,BitVec.add_comm y,BitVec.sub_add_cancel]
  refine ⟨a,b,?_,call,call₂⟩
  rcases spread with l | r
  · exact (next a b l).imp_right Or.inl
  · exact (next b a r).imp Eq.symm Or.inr

end IsaWitness.Chip.GB10
end
