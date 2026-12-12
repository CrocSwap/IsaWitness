/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_penultimate_fault {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∀ row ∈ first :: rest, (addr row - addr first).toNat = 13 →
      addr first + 14#64 ≠ addr first + 15#64 ∧
      ∃ va : BitVec 64, (va = addr first + 14#64 ∨ va = addr first + 15#64) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq addr row seen offset
  obtain ⟨va,hi,after,call⟩ :=
    gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
  have lo : 13 < (va - addr first).toNat := offset ▸ after row seen
  change (va - addr first).toNat ≤ 15 at hi
  constructor
  · intro e
    have h := congrArg (fun v : BitVec 64 => v - addr first) e
    change addr first + 14#64 - addr first = addr first + 15#64 - addr first at h
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.add_comm,BitVec.add_sub_cancel] at h
    contradiction
  refine ⟨va,?_,call⟩
  have step : va - addr first = 14#64 ∨ va - addr first = 15#64 := by
    rcases (show (va - addr first).toNat = 14 ∨ (va - addr first).toNat = 15 by omega) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  have add := BitVec.sub_add_cancel va (addr first)
  rcases step with h | h
  · left; rw [h,BitVec.add_comm] at add; exact add.symm
  · right; rw [h,BitVec.add_comm] at add; exact add.symm

end IsaWitness.Chip.GB10
end
