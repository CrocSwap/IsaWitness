/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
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
theorem gb10_sve_nibble_safe {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    ∃ va : BitVec 64, some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      (∀ row ∈ dataVATraceV3 (eventDelta s final),
        va.toNat % 16 ≠ (row.1.getD 0) % 16) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above pos
  obtain ⟨va,fresh,near,call⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  refine ⟨va,fresh,?_,call⟩
  intro row mem
  let start := BitVec.ofNat 64 (row.1.getD 0)
  let gap := va - start
  have limits : 0 < gap.toNat ∧ gap.toNat ≤ 15 := near row mem
  have eq : (gap.toNat + start.toNat) % 2^64 = va.toNat := by
    rw [← BitVec.toNat_add,show gap + start = va from BitVec.sub_add_cancel _ _]
  have low : start.toNat % 16 = (row.1.getD 0) % 16 := by
    unfold start
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  rw [← low]
  omega

end IsaWitness.Chip.GB10
end
