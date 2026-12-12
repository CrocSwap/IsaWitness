/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultPageCount
public import IsaWitness.Chip.GB10.SveNextFault
public import IsaWitness.Chip.GB10.SvePageOrder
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
theorem gb10_sve_fourteen_candidates {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 14 →
    ∀ (head : Option Nat × Nat × Bool) tail, dataVATraceV3 (eventDelta s final) = head :: tail →
    let first := BitVec.ofNat 64 (head.1.getD 0)
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ va : BitVec 64, (va = first + 14#64 ∨ va = first + 15#64) ∧
      (∀ row ∈ rows, let d := (va - BitVec.ofNat 64 (row.1.getD 0)).toNat
                     0 < d ∧ d ≤ 15) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above count head tail eq first rows
  obtain ⟨va,_,near,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above (by omega)
  have lo := (gb10_sve_fault_page_count H matched host wb aligned view p hp hit ok eq va near).1
  rw [count] at lo
  have hi : (va - first).toNat ≤ 15 := (near head (by rw [eq]; exact List.mem_cons_self)).2
  change 14 ≤ (va - first).toNat at lo
  have split : va - first = 14#64 ∨ va - first = 15#64 := by
    have h : (va - first).toNat = 14 ∨ (va - first).toNat = 15 := by omega
    exact h.imp (fun e => BitVec.eq_of_toNat_eq e) (fun e => BitVec.eq_of_toNat_eq e)
  refine ⟨va,?_,near,call⟩
  rcases split with a | b
  · left
    rw [← a,BitVec.add_comm first,BitVec.sub_add_cancel]
  · right
    rw [← b,BitVec.add_comm first,BitVec.sub_add_cancel]

end IsaWitness.Chip.GB10
end
