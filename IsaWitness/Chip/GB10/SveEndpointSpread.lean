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
theorem gb10_sve_endpoint_spread {real : Type} [SailReal real]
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
      first.1 = first₂.1 →
      ∀ row ∈ first :: rest, ∀ row₂ ∈ first₂ :: rest₂, row.1 = row₂.1 →
      let j := (BitVec.ofNat 64 (row.1.getD 0) - BitVec.ofNat 64 (first.1.getD 0)).toNat
      ∃ va va₂ : BitVec 64,
        ((va - va₂).toNat ≤ 14 - j ∨
         (va₂ - va).toNat ≤ 14 - j) ∧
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
  intro above above₂ first rest first₂ rest₂ left right same row hr row₂ hr₂ shared j
  obtain ⟨a,hi,prior,call⟩ := gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest left
  obtain ⟨b,hi₂,prior₂,call₂⟩ := gb10_sve_fault_range H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ first₂ rest₂ right
  refine ⟨a,b,?_,call,call₂⟩
  let start := BitVec.ofNat 64 (first.1.getD 0)
  have lo : j < (a - start).toNat := prior row hr
  have lo₂ := prior₂ row₂ hr₂
  dsimp only at lo₂ hi₂
  rw [← same,← shared] at lo₂
  rw [← same] at hi₂
  change j < (b - start).toNat at lo₂
  have ordered (x y : BitVec 64) (low : j < (y - start).toNat) (high : (x - start).toNat ≤ 15)
      (le : (y - start).toNat ≤ (x - start).toNat) : (x - y).toNat ≤ 14 - j := by
    have sub : (x - start) - (y - start) = x - y := by
      rw [BitVec.sub_sub,BitVec.add_comm start,BitVec.sub_add_cancel]
    rw [← sub,BitVec.toNat_sub]
    have lim := (x - start).isLt
    have lim₂ := (y - start).isLt
    omega
  rcases Nat.le_total (a - start).toNat (b - start).toNat with h | h
  · exact .inr (ordered b a lo hi₂ h)
  · exact .inl (ordered a b lo₂ hi h)

end IsaWitness.Chip.GB10
end
